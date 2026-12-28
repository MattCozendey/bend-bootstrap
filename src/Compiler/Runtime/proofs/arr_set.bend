# arrays: Rt.array.set
# =====================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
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

# Results of a code
# -----------------

# Ad2.Tries for a code c with the locals ls
def T(+c: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +k: Nat, +z: Sp.Tree) -> Data:
  Sp.Alt(Hp.Ex(Nt.State, t => Sp.And(D.Does(c, q, ls, s, fs, Nt.Res.ret{Nt.Wd.none{}, t}), Sp.And(As.Moves(s, t), A.Flat.is(Nt.State.flat(t), ds, max)))),
    Hp.Ex(Nat, a => Hp.Ex(Nt.State, t => Hp.Ex(List<&2, A.Blk>, xs => Sp.And(D.Does(c, q, ls, s, fs, Nt.Res.ret{Nt.Wd.arr{a, 0n, k, True{}}, t}),
      Sp.And(As.Moves(s, t), Sp.And(A.Flat.is(Nt.State.flat(t), xs, max), Sp.And(A.Dir.after(ds, xs), A.Arr(xs, a, 0n, k, z)))))))))

def t.map(+c: Nt.Ins, +d: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +l2: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +k: Nat, +z: Sp.Tree, h: T(c, q, ls, s, fs, ds, max, k, z),
  g: @+r: Nt.Res -> D.Does(c, q, ls, s, fs, r) -> D.Does(d, q, l2, s, fs, r)) -> T(d, q, l2, s, fs, ds, max, k, z):
  match h:
    case Inl{Tuple{+t, Tuple{e, rest}}}:
      Inl{(t, (g(Nt.Res.ret{Nt.Wd.none{}, t}, e), rest))}
    case Inr{Tuple{+a, Tuple{+t, Tuple{+xs, Tuple{e, rest}}}}}:
      Inr{(a, (t, (xs, (g(Nt.Res.ret{Nt.Wd.arr{a, 0n, k, True{}}, t}, e), rest))))}

def t.of(+c: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +k: Nat, +z: Sp.Tree, +r: Nt.Res, h: Ad2.Tries(ds, max, s, r, k, z), g: @+x: Nt.Res -> {r == x : Nt.Res} -> D.Does(c, q, ls, s, fs, x)) -> T(c, q, ls, s, fs, ds, max, k, z):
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

def set.fun(+fs: List<&2, Nt.Fun>, h: Set.found(fs)) -> Set.code(fs):
  (a, _) = h
  a

def set.shape(+fs: List<&2, Nt.Fun>, h: Set.found(fs)) -> Ash.Shape.found(fs):
  (_, (a, _)) = h
  a

def set.copies(+fs: List<&2, Nt.Fun>, h: Set.found(fs)) -> Ac.Copy.found(fs):
  (_, (_, (a, _))) = h
  a

def set.log(+fs: List<&2, Nt.Fun>, h: Set.found(fs)) -> Alo.Log.found(fs):
  (_, (_, (_, a))) = h
  a

def all.move(+fs: List<&2, Nt.Fun>, h: Af.All.found(fs)) -> Aw.Move.found(fs):
  (_, (_, a)) = h
  a

# the locals: the array w, whose version is a, of the shape t in the block at b
def Ls(+w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, rest: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  Con{w, Con{Nt.Wd.num{i}, Con{v, Con{Nt.Wd.adr{a}, Con{A.Sh.wd(t, b), Con{Nt.Wd.num{A.Sh.r(t)}, Con{tw, rest}}}}}}}

# Numbers
# -------

def b.exp(u: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +ls: List<&2, Nt.Wd>, +fb: {Nt.Nat.fits(b) == True{} : Bool}) -> {Nt.State.exp(u, Set.b(), Ls(w, i, v, a, t, b, tw, ls)) == Some{Nt.Wd.adr{b}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ag.sh.adr(t, b, fb)

def el.exp(u: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +ls: List<&2, Nt.Wd>, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +in: Sp.Le(Ag.Place(A.Sh.r(t), i, b), end), +fb: {Nt.Nat.fits(b) == True{} : Bool}) ->
  {Nt.State.exp(u, Rt.Block.at(Set.b(), Rt.L(5n), Rt.L(1n)), Ls(w, i, v, a, t, b, tw, ls)) == Some{Nt.Wd.adr{Ag.Place(A.Sh.r(t), i, b)}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ag.place.exp(Nt.Op.run(Nt.Op.adr{}, A.Sh.wd(t, b), Nt.Wd.none{}), Some{Nt.Wd.num{A.Sh.r(t)}}, Some{Nt.Wd.num{i}}, A.Sh.r(t), b, i, Ag.sh.adr(t, b, fb), {==}, {==}, end, c, in)

def loc.exp(u: Nt.State, +j: Nat, +ls: List<&2, Nt.Wd>, +y: Nt.Wd, h: {Nt.Wds.get(ls, j) == Some{y} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(u, Rt.L(j), ls) == Some{y} : Maybe<&2, Nt.Wd>}:
  Ar.loc(u, j, ls, y, h)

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
      +u1 = {Nt.State{m1, g1, p1, x1, o1} : Nt.State}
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
def plus.loc(u: Nt.State, +j: Nat, +c: Nat, +k: Nat, +ls: List<&2, Nt.Wd>, +h: {Nt.Wds.get(ls, j) == Some{Nt.Wd.adr{c}} : Maybe<&2, Nt.Wd>}, +fk: {Nt.Nat.fits(Nat.add(k, c)) == True{} : Bool}) -> {Nt.State.exp(u, Rt.Plus(Rt.L(j), Rt.N(k)), ls) == Some{Nt.Wd.adr{Nat.add(k, c)}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.op.at(Nt.Op.plus{}, Nt.Wds.get(ls, j), Some{Nt.Wd.num{k}}, Nt.Wd.adr{c}, Nt.Wd.num{k}, Some{Nt.Wd.adr{Nat.add(k, c)}}, h, {==}, Ao.plus(c, k, Nat.add(k, c), {==}, fk))

def num.loc(u: Nt.State, +j: Nat, +a: Nat, +ls: List<&2, Nt.Wd>, +h: {Nt.Wds.get(ls, j) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}, +fa: {Nt.Nat.fits(a) == True{} : Bool}) -> {Nt.State.exp(u, Rt.Num(Rt.L(j)), ls) == Some{Nt.Wd.num{a}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.op.at(Nt.Op.span{}, Nt.Wds.get(ls, j), Some{Nt.Wd.adr{0n}}, Nt.Wd.adr{a}, Nt.Wd.adr{0n}, Some{Nt.Wd.num{a}}, h, {==}, Ao.num.adr(a, fa))

# the local j is the number q
def adr.loc(u: Nt.State, +j: Nat, +q: Nat, +ls: List<&2, Nt.Wd>, +h: {Nt.Wds.get(ls, j) == Some{Nt.Wd.num{q}} : Maybe<&2, Nt.Wd>}, +fq: {Nt.Nat.fits(q) == True{} : Bool}) -> {Nt.State.exp(u, Rt.Adr(0n, Rt.L(j)), ls) == Some{Nt.Wd.adr{q}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.op.at(Nt.Op.plus{}, Some{Nt.Wd.adr{0n}}, Nt.Wds.get(ls, j), Nt.Wd.adr{0n}, Nt.Wd.num{q}, Some{Nt.Wd.adr{q}}, {==}, h, Alo.adr.exp(q, fq))

def adr.more(u: Nt.State, +j: Nat, +q: Nat, +k: Nat, +ls: List<&2, Nt.Wd>, +h: {Nt.State.exp(u, Rt.Adr(0n, Rt.L(j)), ls) == Some{Nt.Wd.adr{q}} : Maybe<&2, Nt.Wd>}, +fk: {Nt.Nat.fits(Nat.add(k, q)) == True{} : Bool}) -> {Nt.State.exp(u, Rt.Plus(Rt.Adr(0n, Rt.L(j)), Rt.N(k)), ls) == Some{Nt.Wd.adr{Nat.add(k, q)}} : Maybe<&2, Nt.Wd>}:
  match u h:
    case Nt.State{_, _, _, _, _} +e:
      Ao.op.at(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{0n}}, Nt.Wds.get(ls, j)), Some{Nt.Wd.num{k}}, Nt.Wd.adr{q}, Nt.Wd.num{k}, Some{Nt.Wd.adr{Nat.add(k, q)}}, e, {==}, Ao.plus(q, k, Nat.add(k, q), {==}, fk))

def add.loc(u: Nt.State, +j: Nat, +r: Nat, +k: Nat, +ls: List<&2, Nt.Wd>, +h: {Nt.Wds.get(ls, j) == Some{Nt.Wd.num{r}} : Maybe<&2, Nt.Wd>}, +fk: {Nt.Nat.fits(Nat.add(k, r)) == True{} : Bool}) -> {Nt.State.exp(u, Rt.Add(Rt.L(j), Rt.N(k)), ls) == Some{Nt.Wd.num{Nat.add(k, r)}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.op.at(Nt.Op.add{}, Nt.Wds.get(ls, j), Some{Nt.Wd.num{k}}, Nt.Wd.num{r}, Nt.Wd.num{k}, Some{Nt.Wd.num{Nat.add(k, r)}}, h, {==}, Ao.add(r, k, Nat.add(k, r), {==}, fk))

# where the free room of the chunk starts after the entry
def free.exp(u: Nt.State, +r: Nat, +q: Nat, +ls: List<&2, Nt.Wd>, +h: {Nt.State.exp(u, Rt.Add(Rt.L(5n), Rt.N(3n)), ls) == Some{Nt.Wd.num{3n+r}} : Maybe<&2, Nt.Wd>}, +g: {Nt.Wds.get(ls, 10n) == Some{Nt.Wd.num{q}} : Maybe<&2, Nt.Wd>}, +fe: {Nt.Nat.fits(Nat.add(3n+r, q)) == True{} : Bool}) ->
  {Nt.State.exp(u, Rt.Add(Rt.L(10n), Rt.Add(Rt.L(5n), Rt.N(3n))), ls) == Some{Nt.Wd.num{Nat.add(3n+r, q)}} : Maybe<&2, Nt.Wd>}:
  match u h:
    case Nt.State{+m1, +g1, +p1, +x1, +o1} +e:
      Ao.op.at(Nt.Op.add{}, Nt.Wds.get(ls, 10n), Nt.State.exp(Nt.State{m1, g1, p1, x1, o1}, Rt.Add(Rt.L(5n), Rt.N(3n)), ls), Nt.Wd.num{q}, Nt.Wd.num{3n+r}, Some{Nt.Wd.num{Nat.add(3n+r, q)}}, g, e, Ao.add(q, 3n+r, Nat.add(3n+r, q), {==}, fe))

def ret.exp(u: Nt.State, +w: Nt.Wd, +q: Nat, +ls: List<&2, Nt.Wd>, +k: Nat, +deep: Sp.Le(k, Nt.Flat.depth()), +f8: {Nt.Nat.fits8(q) == True{} : Bool}, +h: {Nt.State.exp(u, Rt.Adr(0n, Rt.L(10n)), Con{w, ls}) == Some{Nt.Wd.adr{q}} : Maybe<&2, Nt.Wd>}, +cw: {Nt.State.exp(u, Rt.Block.count(Rt.L(0n)), Con{w, ls}) == Some{Nt.Wd.num{Nt.Flat.size(k)}} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exp(u, Nt.Exp.op{Nt.Op.arr{}, Rt.Adr(0n, Rt.L(10n)), Rt.Block.count(Rt.L(0n))}, Con{w, ls}) == Some{Nt.Wd.arr{q, 0n, k, True{}}} : Maybe<&2, Nt.Wd>}:
  match u h cw:
    case Nt.State{+m1, +g1, +p1, +x1, +o1} +e1 +e2:
      +u1 = {Nt.State{m1, g1, p1, x1, o1} : Nt.State}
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

# the end of the code, after the words of the entry
def push.last(+u4: Nt.State, +u6: Nt.State, +q1: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +n: Nat, +k: Nat, +c: Nat, +q: Nat, +fs: List<&2, Nt.Fun>, +end: Nat, +cap: Ft.Cap(Sp.Pages.most(), end), +e4: {end == A.Flat.end(Nt.State.flat(u4)) : Nat}, +e6: {end == A.Flat.end(Nt.State.flat(u6)) : Nat},
  +hc: Sp.Le(3n+c, end), +hq: Sp.Le(Nat.add(3n+A.Sh.r(t), q), end), +hb: Sp.Le(3n+b, end), +deep: Sp.Le(k, Nt.Flat.depth()), cw: @+u: Nt.State -> @+ls: List<&2, Nt.Wd> -> {Nt.State.exp(u, Rt.Block.count(Rt.L(0n)), Con{w, ls}) == Some{Nt.Wd.num{Nt.Flat.size(k)}} : Maybe<&2, Nt.Wd>},
  +rp: {Aw.Set.run(q1, v, Ag.Place(A.Sh.r(t), i, b), 0n, A.Sh.r(t), Mark(u4, 2n+c, Nat.add(3n+A.Sh.r(t), q)), fs) == Nt.Res.ret{Nt.Wd.num{0n}, u6} : Nt.Res}) ->
  D.Does(Rt.Put(Rt.Plus(Rt.L(9n), Rt.N(2n)), Rt.Add(Rt.L(10n), Rt.Add(Rt.L(5n), Rt.N(3n))), Nt.Ins.call{Rt.Rt.array.put(), [Rt.L(2n), Rt.L(11n), Rt.N(0n), Rt.L(5n)], Rt.Put(Set.b(), Rt.L(10n), Nt.Ins.ret{Nt.Exp.op{Nt.Op.arr{}, Rt.Adr(0n, Rt.L(10n)), Rt.Block.count(Rt.L(0n))}})}), q1,
    Lc(w, i, v, a, t, b, tw, n, c, [Nt.Wd.num{q}, Nt.Wd.adr{Ag.Place(A.Sh.r(t), i, b)}, Nt.Wd.num{0n}]), u4, fs, Nt.Res.ret{Nt.Wd.arr{q, 0n, k, True{}}, Mark(u6, b, q)}):
  +r = A.Sh.r(t)
  +x = Ag.Place(r, i, b)
  +l1 = Lc(w, i, v, a, t, b, tw, n, c, [Nt.Wd.num{q}, Nt.Wd.adr{x}, Nt.Wd.num{0n}])
  +l2 = Lc(w, i, v, a, t, b, tw, n, c, [Nt.Wd.num{q}, Nt.Wd.adr{x}, Nt.Wd.num{0n}, Nt.Wd.num{0n}])
  +z = Nat.add(3n+r, q)
  +u5 = Mark(u4, 2n+c, z)
  +u7 = Mark(u6, b, q)
  +f3 = {Ft.below(3n+r, end, cap, L.lin([r, q, end], L.P{L.C{3n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (hq, Unit{}), {==})) : {Nt.Nat.fits(3n+r) == True{} : Bool}}
  +fq = {Ft.below(q, end, cap, L.lin([r, q, end], L.V{1n}, L.V{2n}, [L.F{L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (hq, Unit{}), {==})) : {Nt.Nat.fits(q) == True{} : Bool}}
  +fb = {Ft.below(b, end, cap, L.lin([b, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (hb, Unit{}), {==})) : {Nt.Nat.fits(b) == True{} : Bool}}
  +lr = {[Nt.Wd.num{a}, Nt.Wd.num{n}, Nt.Wd.adr{c}, Nt.Wd.num{q}, Nt.Wd.adr{x}, Nt.Wd.num{0n}, Nt.Wd.num{0n}] : List<&2, Nt.Wd>}
  (Nt.Wd.num{z}, (u5, (free.exp(u4, r, q, l1, add.loc(u4, 5n, r, 3n, l1, {==}, f3), {==}, Ft.below(z, end, cap, hq)), (Ao.store(u4, Nt.State.flat(u4), Nt.State.exp(u4, Rt.Plus(Rt.L(9n), Rt.N(2n)), l1), 2n+c, Nt.Wd.num{z}, {==}, plus.loc(u4, 9n, c, 2n, l1, {==}, Ft.below(2n+c, end, cap, L.lin([c, end], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (hc, Unit{}), {==}))), (%e4 : Sp.Le(3n+c, _); hc)),
    ([v, Nt.Wd.adr{x}, Nt.Wd.num{0n}, Nt.Wd.num{r}], (Nt.Wd.num{0n}, (u6, (exps.cons(u5, Rt.L(2n), [Rt.L(11n), Rt.N(0n), Rt.L(5n)], l1, v, [Nt.Wd.adr{x}, Nt.Wd.num{0n}, Nt.Wd.num{r}], loc.exp(u5, 2n, l1, v, {==}), exps.cons(u5, Rt.L(11n), [Rt.N(0n), Rt.L(5n)], l1, Nt.Wd.adr{x}, [Nt.Wd.num{0n}, Nt.Wd.num{r}], loc.exp(u5, 11n, l1, Nt.Wd.adr{x}, {==}), nums.exp(u5, 5n, r, l1, {==}))), (rp,
      (Nt.Wd.num{q}, (u7, (loc.exp(u6, 10n, l2, Nt.Wd.num{q}, {==}), (Ao.store(u6, Nt.State.flat(u6), Nt.State.exp(u6, Set.b(), l2), b, Nt.Wd.num{q}, {==}, b.exp(u6, w, i, v, a, t, b, tw, lr, fb), (%e6 : Sp.Le(1n+b, _); L.lin([b, end], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (hb, Unit{}), {==}))),
        (Nt.Wd.arr{q, 0n, k, True{}}, (ret.exp(u7, w, q, Con{Nt.Wd.num{i}, Con{v, Con{Nt.Wd.adr{a}, Con{A.Sh.wd(t, b), Con{Nt.Wd.num{r}, Con{tw, lr}}}}}}, k, deep, Ft.eight(q, end, cap, L.lin([r, q, end], L.P{L.C{1n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (hq, Unit{}), {==})), adr.loc(u7, 10n, q, l2, {==}, fq), cw(u7, Con{Nt.Wd.num{i}, Con{v, Con{Nt.Wd.adr{a}, Con{A.Sh.wd(t, b), Con{Nt.Wd.num{r}, Con{tw, lr}}}}}})), {==})))))))))))))))

# the whole code
def push.does(+s: Nt.State, +u0: Nt.State, +u4: Nt.State, +q1: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +n: Nat, +c: Nat, +q: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +o: Nt.Res, +end: Nat, +cap: Ft.Cap(Sp.Pages.most(), end), +hf: {Nt.State.flat(u0) == f : Nt.Wd}, +ef: {end == A.Flat.end(f) : Nat},
  +hc: Sp.Le(3n+c, end), +hq: Sp.Le(Nat.add(3n+A.Sh.r(t), q), end), +hb: Sp.Le(3n+b, end), +hx: Sp.Le(Ag.Place(A.Sh.r(t), i, b), end), +fa: {Nt.Nat.fits(a) == True{} : Bool}, +i2: A.Is(Nt.Flat.ws(f), 2n+c, Nt.Wd.num{q}), +rl: {Alo.Log.run(q1, 3n+A.Sh.r(t), s, fs) == Nt.Res.ret{Nt.Wd.adr{c}, u0} : Nt.Res},
  +rm: {Aw.Move.run(q1, Ag.Place(A.Sh.r(t), i, b), 3n+q, 0n, A.Sh.r(t), S3(u0, f, q, t, b, a, i), fs) == Nt.Res.ret{Nt.Wd.num{0n}, u4} : Nt.Res},
  h: D.Does(Rt.Put(Rt.Plus(Rt.L(9n), Rt.N(2n)), Rt.Add(Rt.L(10n), Rt.Add(Rt.L(5n), Rt.N(3n))), Nt.Ins.call{Rt.Rt.array.put(), [Rt.L(2n), Rt.L(11n), Rt.N(0n), Rt.L(5n)], Rt.Put(Set.b(), Rt.L(10n), Nt.Ins.ret{Nt.Exp.op{Nt.Op.arr{}, Rt.Adr(0n, Rt.L(10n)), Rt.Block.count(Rt.L(0n))}})}), q1,
    Lc(w, i, v, a, t, b, tw, n, c, [Nt.Wd.num{q}, Nt.Wd.adr{Ag.Place(A.Sh.r(t), i, b)}, Nt.Wd.num{0n}]), u4, fs, o)) -> D.Does(Set.push(), q1, L8(w, i, v, a, t, b, tw, n), s, fs, o):
  +r = A.Sh.r(t)
  +x = Ag.Place(r, i, b)
  +g1 = G1(f, q, t, b)
  +g2 = G2(f, q, t, b, a)
  +g3 = G3(f, q, t, b, a, i)
  +s1 = Ao.With(u0, g1)
  +s2 = Ao.With(s1, g2)
  +s3 = S3(u0, f, q, t, b, a, i)
  +e1 = {Equal.trans(Nat, end, A.Flat.end(f), A.Flat.end(g1), ef, Aw.wrote.end(f, q, A.Sh.wd(t, b))) : {end == A.Flat.end(g1) : Nat}}
  +e2 = {Equal.trans(Nat, end, A.Flat.end(g1), A.Flat.end(g2), e1, Aw.wrote.end(g1, 1n+q, Nt.Wd.num{a})) : {end == A.Flat.end(g2) : Nat}}
  +l0 = L8(w, i, v, a, t, b, tw, n)
  +lc = Lc(w, i, v, a, t, b, tw, n, c, Nil{})
  +lq = Lc(w, i, v, a, t, b, tw, n, c, [Nt.Wd.num{q}])
  +lx = Lc(w, i, v, a, t, b, tw, n, c, [Nt.Wd.num{q}, Nt.Wd.adr{x}])
  +f3 = {Ft.below(3n+r, end, cap, L.lin([r, q, end], L.P{L.C{3n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (hq, Unit{}), {==})) : {Nt.Nat.fits(3n+r) == True{} : Bool}}
  +fq = {Ft.below(q, end, cap, L.lin([r, q, end], L.V{1n}, L.V{2n}, [L.F{L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (hq, Unit{}), {==})) : {Nt.Nat.fits(q) == True{} : Bool}}
  +fb = {Ft.below(b, end, cap, L.lin([b, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (hb, Unit{}), {==})) : {Nt.Nat.fits(b) == True{} : Bool}}
  +q3 = {L.lin([r, q, end], L.P{L.C{3n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (hq, Unit{}), {==}) : Sp.Le(3n+q, end)}
  ([Nt.Wd.num{3n+r}], (Nt.Wd.adr{c}, (u0, (exps.cons(s, Rt.Add(Rt.L(5n), Rt.N(3n)), Nil{}, l0, Nt.Wd.num{3n+r}, Nil{}, add.loc(s, 5n, r, 3n, l0, {==}, f3), nil.exp(s, l0)), (rl, Inr{(Ar.none.test(u0, 9n, Nt.Wd.adr{c}, False{}, lc, {==}, {==}),
    (Nt.Wd.num{q}, (Ao.fetch(u0, f, Nt.State.exp(u0, Rt.Plus(Rt.L(9n), Rt.N(2n)), lc), 2n+c, Nt.Wd.num{q}, hf, plus.loc(u0, 9n, c, 2n, lc, {==}, Ft.below(2n+c, end, cap, L.lin([c, end], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (hc, Unit{}), {==}))), (%ef : Sp.Le(3n+c, _); hc), i2),
      (Nt.Wd.adr{x}, (el.exp(u0, w, i, v, a, t, b, tw, [Nt.Wd.num{a}, Nt.Wd.num{n}, Nt.Wd.adr{c}, Nt.Wd.num{q}], end, cap, hx, fb),
        (A.Sh.wd(t, b), (s1, (loc.exp(u0, 4n, lx, A.Sh.wd(t, b), {==}), (Ao.store(u0, f, Nt.State.exp(u0, Rt.Adr(0n, Rt.L(10n)), lx), q, A.Sh.wd(t, b), hf, adr.loc(u0, 10n, q, lx, {==}, fq), (%ef : Sp.Le(1n+q, _); L.lin([q, end], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (q3, Unit{}), {==}))),
          (Nt.Wd.num{a}, (s2, (num.loc(s1, 3n, a, lx, {==}, fa), (Ao.store(s1, g1, Nt.State.exp(s1, Rt.Plus(Rt.Adr(0n, Rt.L(10n)), Rt.N(1n)), lx), 1n+q, Nt.Wd.num{a}, Ao.flat.with(u0, g1), adr.more(s1, 10n, q, 1n, lx, adr.loc(s1, 10n, q, lx, {==}, fq), Ft.below(1n+q, end, cap, L.lin([q, end], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (q3, Unit{}), {==}))), (%e1 : Sp.Le(2n+q, _); L.lin([q, end], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (q3, Unit{}), {==}))),
            (Nt.Wd.num{i}, (s3, (loc.exp(s2, 1n, lx, Nt.Wd.num{i}, {==}), (Ao.store(s2, g2, Nt.State.exp(s2, Rt.Plus(Rt.Adr(0n, Rt.L(10n)), Rt.N(2n)), lx), 2n+q, Nt.Wd.num{i}, Ao.flat.with(s1, g2), adr.more(s2, 10n, q, 2n, lx, adr.loc(s2, 10n, q, lx, {==}, fq), Ft.below(2n+q, end, cap, L.lin([q, end], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (q3, Unit{}), {==}))), (%e2 : Sp.Le(3n+q, _); q3)),
              ([Nt.Wd.adr{x}, Nt.Wd.adr{3n+q}, Nt.Wd.num{0n}, Nt.Wd.num{r}], (Nt.Wd.num{0n}, (u4, (exps.cons(s3, Rt.L(11n), [Rt.Plus(Rt.Adr(0n, Rt.L(10n)), Rt.N(3n)), Rt.N(0n), Rt.L(5n)], lx, Nt.Wd.adr{x}, [Nt.Wd.adr{3n+q}, Nt.Wd.num{0n}, Nt.Wd.num{r}], loc.exp(s3, 11n, lx, Nt.Wd.adr{x}, {==}),
                exps.cons(s3, Rt.Plus(Rt.Adr(0n, Rt.L(10n)), Rt.N(3n)), [Rt.N(0n), Rt.L(5n)], lx, Nt.Wd.adr{3n+q}, [Nt.Wd.num{0n}, Nt.Wd.num{r}], adr.more(s3, 10n, q, 3n, lx, adr.loc(s3, 10n, q, lx, {==}, fq), Ft.below(3n+q, end, cap, q3)), nums.exp(s3, 5n, r, lx, {==}))), (rm, h))))))))))))))))))))))})))))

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

def newest.trans(+ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, +g: Nt.Wd, +max: Nat, +b: Nat, +y: A.Blk, +af: A.Dir.after(ds, xs), h: Av.Newest(xs, g, max, b, y)) -> Av.Newest(ds, g, max, b, y):
  (+ys, (is1, (af2, has2))) = h
  (ys, (is1, (Ad.after.trans(ds, xs, ys, af, af2), has2)))

def mem.two(+f: Nt.Wd, +g: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +q: Nat, +b: Nat, +t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +i: Nat, +w0: A.Row(), +row: A.Row(), +has: Aw.Has(f, Au.Newer(A.Sh.r(t), b, i, row, q), g), +rv: A.Row.is(A.Sh.r(t), row), +get: {A.Els.get(es, i) == Some{w0} : Maybe<&2, A.Row()>}, +lt: Sp.Le(1n+i, Nt.Flat.size(k)),
  +new: A.Olds.fresh(q, us, 2n+b), h: Av.Entered(ds, f, max, b, A.Blk{t, k, es, us}, q, A.Ent{t, b, A.Olds.top(us, 2n+b), i, w0})) -> Av.Newest(ds, g, max, b, Au.Pushed(t, k, es, us, q, i, w0, row)):
  (+xs, (+flat, (+af, (+hb, (+logs, more))))) = h
  newest.trans(ds, xs, g, max, b, Au.Pushed(t, k, es, us, q, i, w0, row), af, Av.newer.flat(f, g, xs, max, b, t, k, es, us, q, i, w0, row, has, hb, rv, get, lt, new, logs, more, flat))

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
  +in = {Av.flat.dir(f, xs, max, flat) : A.Dir.in(xs, Nt.Flat.ws(f))}
  +new = {Ad.fresh.is(xs, Nt.Flat.ws(f), in, m, vs, c, L.lin([r, q, m, c], L.P{L.C{1n}, L.V{1n}}, L.P{L.C{3n}, L.P{L.V{2n}, L.V{3n}}}, [L.F{L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, L.P{L.C{3n}, L.P{L.V{2n}, L.V{3n}}}}], (room, Unit{}), {==}), hc, t, k, es, us, b, hb, Av.linked.at(xs, xs, b, A.Blk{t, k, es, us}, flat.links(f, xs, max, flat), hb)) : A.Olds.fresh(q, us, 2n+b)}
  mem.two(g1, g, xs, max, q, b, t, k, es, us, i, w0, row, h2, rv, get, lt, new, Av.enter.flat(f, g1, xs, max, c, m, vs, b, t, k, es, us, e, h1, hc, hb, (%Equal.sym(Nat, List.length(&2, Nt.Wd, w0), r, l0) : Sp.Le(Nat.add(3n+_, q), 3n+Nat.add(m, c)); room), (l0, Unit{}), flat))

def set.len(+r: Nat, +w: List<&2, Nt.Wd>, h: A.Row.is(r, w)) -> {List.length(&2, Nt.Wd, w) == r : Nat}:
  (a, _) = h
  a

def tree.push(+t: A.Sh, +k: Nat, +i: Nat, +es: List<&2, A.Row()>, +row: List<&2, Nt.Wd>, +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat}) -> {At.Tree.put(k, i, A.Row.tree(t, row), A.Els.tree(t, k, 0n, es)) == A.Els.tree(t, k, 0n, A.Els.set(es, i, row)) : Sp.Tree}:
  +z = A.Row.tree(t, row)
  %K.add.zero(i) : {At.Tree.put(k, i, z, A.Els.tree(t, k, 0n, es)) == A.Els.tree(t, k, 0n, A.Els.set(es, _, row)) : Sp.Tree}
  Equal.sym(Sp.Tree, A.Els.tree(t, k, 0n, A.Els.set(es, Nat.add(i, 0n), row)), At.Tree.put(k, i, z, A.Els.tree(t, k, 0n, es)),
    At.tree.set(t, k, 0n, i, es, row, lt, (%Equal.sym(Nat, A.Els.len(es), Nt.Flat.size(k), len) : Sp.Le(1n+Nat.add(i, 0n), _); (%Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)) : Sp.Le(1n+_, Nt.Flat.size(k)); lt))))

def arr.push(+xs: List<&2, A.Blk>, +b: Nat, +t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +q: Nat, +w0: List<&2, Nt.Wd>, +i: Nat, +row: List<&2, Nt.Wd>, +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat},
  has: A.Dir.has(xs, b, Au.Pushed(t, k, es, us, q, i, w0, row))) -> A.Arr(xs, q, 0n, k, At.Tree.put(k, i, A.Row.tree(t, row), A.Els.tree(t, k, 0n, es))):
  +n = Nt.Flat.size(k)
  +y = {A.Els.set(es, i, row) : List<&2, A.Row()>}
  +ly = {Equal.trans(Nat, A.Els.len(y), A.Els.len(es), n, Ae.len.set(es, i, row), len) : {A.Els.len(y) == n : Nat}}
  (t, (y, ((b, (Au.Pushed(t, k, es, us, q, i, w0, row), (has, ({==}, (%Equal.sym(Bool, Nat.is_eq(q, q), True{}, K.eq.refl(q)) : {A.Pick(_, y, A.Vers.at(us, A.Els.undo(y, A.Old{q, i, w0}), 2n+b, q)) == Some{y} : Maybe<&2, List<&2, A.Row()>>}; {==}))))),
    ((%Equal.sym(Nat, A.Els.len(y), n, ly) : Sp.Le(Nat.add(n, 0n), _); L.le.eq(Nat.add(n, 0n), n, K.add.zero(n))), (An.at.zero(k), tree.push(t, k, i, es, row, lt, len))))))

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
  +rv: A.Row.is(A.Sh.r(t), row), +l0: {List.length(&2, Nt.Wd, w0) == A.Sh.r(t) : Nat}, +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat}, +deep: Sp.Le(k, Nt.Flat.depth()), cw: Counts(w, Nt.Flat.size(k)), +fa: {Nt.Nat.fits(A.Olds.top(us, 2n+b)) == True{} : Bool}, +mv0: As.Moves(s, u0),
  +rl: {Alo.Log.run(q1, 3n+A.Sh.r(t), s, fs) == Nt.Res.ret{Nt.Wd.adr{c}, u0} : Nt.Res}, +rm: {Aw.Move.run(q1, Ag.Place(A.Sh.r(t), i, b), 3n+A.Ents.end(vs, c), 0n, A.Sh.r(t), S3(u0, Nt.State.flat(u0), A.Ents.end(vs, c), t, b, A.Olds.top(us, 2n+b), i), fs) == Nt.Res.ret{Nt.Wd.num{0n}, u4} : Nt.Res},
  +m4: As.Moves(u0, u4), +h4: Aw.Has(Nt.State.flat(u0), Au.Entry(A.Ent{t, b, A.Olds.top(us, 2n+b), i, w0}, A.Ents.end(vs, c)), Nt.State.flat(u4)),
  h: Aw.Did(Mark(u4, 2n+c, Nat.add(3n+A.Sh.r(t), A.Ents.end(vs, c))), Nt.State.flat(Mark(u4, 2n+c, Nat.add(3n+A.Sh.r(t), A.Ents.end(vs, c)))), Au.Row.puts(row, Ag.Place(A.Sh.r(t), i, b)), Aw.Set.run(q1, v, Ag.Place(A.Sh.r(t), i, b), 0n, A.Sh.r(t), Mark(u4, 2n+c, Nat.add(3n+A.Sh.r(t), A.Ents.end(vs, c))), fs))) ->
  T(Set.push(), q1, L8(w, i, v, A.Olds.top(us, 2n+b), t, b, tw, Nt.Flat.size(k)), s, fs, ds, max, k, Tree.push(t, k, i, es, row)):
  (+e1, (+e2, (+e3, e40))) = ends
  (_, (_, lt0)) = bl
  (+u6, (+rp, (+m6, h60))) = h
  +lt = {lt0 : Sp.Le(1n+i, Nt.Flat.size(k))}
  +r = A.Sh.r(t)
  +x = Ag.Place(r, i, b)
  +q = A.Ents.end(vs, c)
  +z = Nat.add(3n+r, q)
  +a = A.Olds.top(us, 2n+b)
  +n = Nt.Flat.size(k)
  +f0 = Nt.State.flat(u0)
  +end = A.Flat.end(f0)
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
  +n6 = {Equal.sym(Nat, A.Flat.end(g6), end, Equal.trans(Nat, A.Flat.end(g6), A.Flat.end(g5), end, Aw.has.end(g5, g6, Au.Row.puts(row, x), h6), Aw.has.end(f0, g5, Au.Logged(c, e, q), h5))) : {end == A.Flat.end(g6) : Nat}}
  pushed.of(q1, L8(w, i, v, a, t, b, tw, n), i, row, t, b, k, es, us, w0, s, fs, ds, xs, max, q, u7, lt, len,
    push.does(s, u0, u4, q1, w, i, v, a, t, b, tw, n, c, q, f0, fs, Nt.Res.ret{Nt.Wd.arr{q, 0n, k, True{}}, u7}, end, cap, {==}, {==}, e1, e2, e3, L.lin([r, x, end], L.V{1n}, L.V{2n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}], (e4, Unit{}), {==}), fa, i2, rl, rm, push.last(u4, u6, q1, w, i, v, a, t, b, tw, n, k, c, q, fs, end, cap, n4, n6, e1, e2, e3, deep, cw, rp)),
    As.moves.trans(s, u0, u7, mv0, As.moves.trans(u0, u4, u7, m4, As.moves.trans(u4, u5, u7, As.moves.with(u4, Ao.Wrote(g4, 2n+c, Nt.Wd.num{z})), As.moves.trans(u5, u6, u7, m6, As.moves.with(u6, Ao.Wrote(g6, b, Nt.Wd.num{q})))))), stay,
    mem.push(f0, g5, g7, xs, max, c, m, vs, b, t, k, es, us, i, w0, row, h5, h7, rv, l0, cx, bl))

# the element and the entry are in two blocks
def Far(+r: Nat, +x: Nat, +q: Nat) -> Data:
  Sp.Alt(Sp.Le(Nat.add(r, x), q), Sp.Le(Nat.add(3n+r, q), x))

def far.go(+c: Nat, +m: Nat, +vs: List<&2, A.Ent>, +b: Nat, +t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +i: Nat, +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +room: Sp.Le(Nat.add(3n+A.Sh.r(t), A.Ents.end(vs, c)), 3n+Nat.add(m, c)),
  h: Sp.Alt(Sp.And({c == b : Nat}, {A.Log{m, vs} == A.Blk{t, k, es, us} : A.Blk}), Sp.Alt(Sp.Le(Nat.add(3n+m, c), b), Sp.Le(Nat.add(A.Block.size(A.Sh.r(t), Nt.Flat.size(k)), b), c)))) -> Far(A.Sh.r(t), Ag.Place(A.Sh.r(t), i, b), A.Ents.end(vs, c)):
  match h:
    case Inl{Tuple{_, e}}:
      Empty.absurd(Far(A.Sh.r(t), Ag.Place(A.Sh.r(t), i, b), A.Ents.end(vs, c)), Av.not.blk(m, vs, t, k, es, us, e))
    case Inr{Inl{l}}:
      Inr{L.lin([A.Sh.r(t), A.Ents.end(vs, c), m, c, b, Nat.mul(i, A.Sh.r(t))], L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, L.P{L.V{5n}, L.P{L.C{3n}, L.V{4n}}}, [L.F{L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, L.P{L.C{3n}, L.P{L.V{2n}, L.V{3n}}}}, L.F{L.P{L.P{L.C{3n}, L.V{2n}}, L.V{3n}}, L.V{4n}}], (room, (l, Unit{})), {==})}
    case Inr{Inr{l}}:
      Inl{L.lin([Nat.add(A.Sh.r(t), Ag.Place(A.Sh.r(t), i, b)), Nat.add(A.Block.size(A.Sh.r(t), Nt.Flat.size(k)), b), c, A.Ents.end(vs, c)], L.V{0n}, L.V{3n}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{1n}, L.V{2n}}, L.F{L.P{L.C{3n}, L.V{2n}}, L.V{3n}}], (Au.place.end(A.Sh.r(t), i, Nt.Flat.size(k), b, lt), (l, (Am.ents.low(vs, c), Unit{}))), {==})}

def three(+q: Nat, +t: A.Sh, +b: Nat, +a: Nat, +i: Nat) -> List<&2, Am.Put>:
  [Am.Put{q, A.Sh.wd(t, b)}, Am.Put{1n+q, Nt.Wd.num{a}}, Am.Put{2n+q, Nt.Wd.num{i}}]

def three.in(+q: Nat, +t: A.Sh, +b: Nat, +a: Nat, +i: Nat) -> Au.Inside(three(q, t, b, a, i), q, 3n+q):
  ((K.le.refl(q), L.lin([q], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{3n}, L.V{0n}}, [], Unit{}, {==})), ((L.lin([q], L.V{0n}, L.P{L.C{1n}, L.V{0n}}, [], Unit{}, {==}), L.lin([q], L.P{L.C{2n}, L.V{0n}}, L.P{L.C{3n}, L.V{0n}}, [], Unit{}, {==})), ((L.lin([q], L.V{0n}, L.P{L.C{2n}, L.V{0n}}, [], Unit{}, {==}), K.le.refl(3n+q)), Unit{})))

def far.out(+r: Nat, +x: Nat, +q: Nat, +t: A.Sh, +b: Nat, +a: Nat, +i: Nat, h: Far(r, x, q)) -> Am.Out(three(q, t, b, a, i), x, Nat.add(r, x)):
  match h:
    case Inl{l}:
      Au.out.below(three(q, t, b, a, i), q, 3n+q, x, Nat.add(r, x), l, three.in(q, t, b, a, i))
    case Inr{l}:
      Au.out.above(three(q, t, b, a, i), q, 3n+q, x, Nat.add(r, x), L.lin([r, q, x], L.P{L.C{3n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (l, Unit{}), {==}), three.in(q, t, b, a, i))

def far.move(+r: Nat, +x: Nat, +q: Nat, h: Far(r, x, q)) -> Sp.Alt(Sp.Le(Nat.add(r, x), 3n+q), Sp.Le(Nat.add(r, 3n+q), x)):
  match h:
    case Inl{l}:
      Inl{L.lin([Nat.add(r, x), q], L.V{0n}, L.P{L.C{3n}, L.V{1n}}, [L.F{L.V{0n}, L.V{1n}}], (l, Unit{}), {==})}
    case Inr{l}:
      Inr{L.lin([r, q, x], L.P{L.V{0n}, L.P{L.C{3n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (l, Unit{}), {==})}

# the words of the chunk and of the block
def Words(+f: Nt.Wd, +c: Nat, +vs: List<&2, A.Ent>, +t: A.Sh, +b: Nat, +i: Nat, +w0: A.Row()) -> Data:
  Sp.And(Ends(c, A.Ents.end(vs, c), A.Sh.r(t), b, Ag.Place(A.Sh.r(t), i, b), A.Flat.end(f)), Sp.And(A.Is(Nt.Flat.ws(f), 2n+c, Nt.Wd.num{A.Ents.end(vs, c)}), Sp.And(A.Row.in(w0, Nt.Flat.ws(f), Ag.Place(A.Sh.r(t), i, b)), {List.length(&2, Nt.Wd, w0) == A.Sh.r(t) : Nat})))

def words.go(+f: Nt.Wd, +c: Nat, +m: Nat, +vs: List<&2, A.Ent>, +t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +b: Nat, +i: Nat, +w0: A.Row(), +room: Sp.Le(Nat.add(3n+A.Sh.r(t), A.Ents.end(vs, c)), 3n+Nat.add(m, c)), +get: {A.Els.get(es, i) == Some{w0} : Maybe<&2, A.Row()>}, +lt: Sp.Le(1n+i, Nt.Flat.size(k)),
  hc: Al.Block.is(A.Log{m, vs}, c, Nt.Flat.ws(f), A.Flat.end(f)), hb: Al.Block.is(A.Blk{t, k, es, us}, b, Nt.Flat.ws(f), A.Flat.end(f))) -> Words(f, c, vs, t, b, i, w0):
  ((_, (_, (_, (i2, _)))), (_, ec0)) = hc
  (((_, (fe, _)), (_, (_, (_, els)))), (_, eb0)) = hb
  +r = A.Sh.r(t)
  +end = A.Flat.end(f)
  +ec = {ec0 : Sp.Le(Nat.add(3n+m, c), end)}
  +eb = {eb0 : Sp.Le(Nat.add(A.Block.size(r, Nt.Flat.size(k)), b), end)}
  ((L.lin([m, c, end], L.P{L.C{3n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (ec, Unit{}), {==}), (L.lin([r, A.Ents.end(vs, c), m, c, end], L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, L.V{4n}, [L.F{L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, L.P{L.C{3n}, L.P{L.V{2n}, L.V{3n}}}}, L.F{L.P{L.P{L.C{3n}, L.V{2n}}, L.V{3n}}, L.V{4n}}], (room, (ec, Unit{})), {==}), (L.lin([Nat.mul(Nt.Flat.size(k), r), b, end], L.P{L.C{3n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (eb, Unit{}), {==}), K.le.trans(Nat.add(r, Ag.Place(r, i, b)), Nat.add(A.Block.size(r, Nt.Flat.size(k)), b), end, Au.place.end(r, i, Nt.Flat.size(k), b, lt), eb)))),
    (i2, (Ae.els.at(r, es, Nt.Flat.ws(f), 3n+b, i, w0, els, get), set.len(r, w0, Ae.fine.get(r, es, i, w0, fe, get)))))

def words.of(+f: Nt.Wd, +xs: List<&2, A.Blk>, +max: Nat, +c: Nat, +m: Nat, +vs: List<&2, A.Ent>, +t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +b: Nat, +i: Nat, +w0: A.Row(), cx: Chunked(f, xs, max, c, m, vs, A.Sh.r(t)), bl: Block.at(xs, b, t, k, es, us, i, w0)) -> Sp.And(Words(f, c, vs, t, b, i, w0), Far(A.Sh.r(t), Ag.Place(A.Sh.r(t), i, b), A.Ents.end(vs, c))):
  (+flat, (+hc, room0)) = cx
  (+hb, (+get, lt0)) = bl
  +room = {room0 : Sp.Le(Nat.add(3n+A.Sh.r(t), A.Ents.end(vs, c)), 3n+Nat.add(m, c))}
  +lt = {lt0 : Sp.Le(1n+i, Nt.Flat.size(k))}
  (words.go(f, c, m, vs, t, k, es, us, b, i, w0, room, get, lt, Ag.dir.is(xs, f, max, c, A.Log{m, vs}, flat, hc), Ag.dir.is(xs, f, max, b, A.Blk{t, k, es, us}, flat, hb)), far.go(c, m, vs, b, t, k, es, us, i, lt, room, Ad.apart(xs, c, A.Log{m, vs}, b, A.Blk{t, k, es, us}, hc, hb)))

def ends.last(+c: Nat, +q: Nat, +r: Nat, +b: Nat, +x: Nat, +end: Nat, h: Ends(c, q, r, b, x, end)) -> Sp.Le(Nat.add(r, x), end):
  (_, (_, (_, a))) = h
  a

def ends.entry(+c: Nat, +q: Nat, +r: Nat, +b: Nat, +x: Nat, +end: Nat, h: Ends(c, q, r, b, x, end)) -> Sp.Le(Nat.add(3n+r, q), end):
  (_, (a, _)) = h
  a

def push.mid(+q1: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +w0: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +u0: Nt.State, +xs: List<&2, A.Blk>, +m: Nat, +vs: List<&2, A.Ent>, +c: Nat, +found: Set.found(fs),
  +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(u0))), +ends: Ends(c, A.Ents.end(vs, c), A.Sh.r(t), b, Ag.Place(A.Sh.r(t), i, b), A.Flat.end(Nt.State.flat(u0))), +i2: A.Is(Nt.Flat.ws(Nt.State.flat(u0)), 2n+c, Nt.Wd.num{A.Ents.end(vs, c)}), +cx: Chunked(Nt.State.flat(u0), xs, max, c, m, vs, A.Sh.r(t)), +bl: Block.at(xs, b, t, k, es, us, i, w0), +stay: Ad.Stay(ds, xs),
  +rv: A.Row.is(A.Sh.r(t), row), +l0: {List.length(&2, Nt.Wd, w0) == A.Sh.r(t) : Nat}, +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat}, +deep: Sp.Le(k, Nt.Flat.depth()), cw: Counts(w, Nt.Flat.size(k)), +fa: {Nt.Nat.fits(A.Olds.top(us, 2n+b)) == True{} : Bool}, +mv0: As.Moves(s, u0), +val: Aw.Val(s, v, row), +steps: Sp.Le(1n+A.Sh.r(t), q1),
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
  +g4 = Nt.State.flat(u4)
  +h4 = {h40 : Aw.Has(f0, Au.Entry(e, q), g4)}
  +n4 = {Aw.has.end(f0, g4, Au.Entry(e, q), h4) : {A.Flat.end(g4) == end : Nat}}
  +n5 = {Equal.sym(Nat, A.Flat.end(Nt.State.flat(u5)), end, Equal.trans(Nat, A.Flat.end(Nt.State.flat(u5)), A.Flat.end(g4), end, Aw.has.end(g4, Nt.State.flat(u5), [Am.Put{2n+c, Nt.Wd.num{z}}], mark.has(u4, 2n+c, z)), n4)) : {end == A.Flat.end(Nt.State.flat(u5)) : Nat}}
  +mv4 = {As.moves.trans(u0, s1, u4, As.moves.with(u0, g1), As.moves.trans(s1, s2, u4, As.moves.with(s1, g2), As.moves.trans(s2, s3, u4, As.moves.with(s2, g3), m4))) : As.Moves(u0, u4)}
  +mv5 = {As.moves.trans(s, u0, u5, mv0, As.moves.trans(u0, u4, u5, mv4, As.moves.with(u4, Ao.Wrote(g4, 2n+c, Nt.Wd.num{z})))) : As.Moves(s, u5)}
  push.close(q1, w, i, v, row, t, b, tw, k, es, us, w0, s, fs, ds, max, u0, xs, m, vs, c, u4, cap, ends, i2, cx, bl, stay, rv, l0, len, deep, cw, fa, mv0, rl, rm, mv4, h4,
    Aw.set.run(q1, v, row, x, r, u5, Nt.State.flat(u5), fs, Ac.copy.set(fs, set.copies(fs, found)), {==}, (%n5 : Ft.Cap(Sp.Pages.most(), _); cap), set.len(r, row, rv), (%n5 : Sp.Le(Nat.add(r, x), _); ends.last(c, q, r, b, x, end, ends)), steps, Aw.val.moves(s, u5, v, row, mv5, val)))

def push.some(+q1: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +w0: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +u0: Nt.State, +xs: List<&2, A.Blk>, +m: Nat, +vs: List<&2, A.Ent>, +c: Nat, +found: Set.found(fs),
  +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(u0))), +cx: Chunked(Nt.State.flat(u0), xs, max, c, m, vs, A.Sh.r(t)), +bl: Block.at(xs, b, t, k, es, us, i, w0), +stay: Ad.Stay(ds, xs),
  +rv: A.Row.is(A.Sh.r(t), row), +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat}, +deep: Sp.Le(k, Nt.Flat.depth()), cw: Counts(w, Nt.Flat.size(k)), +fa: {Nt.Nat.fits(A.Olds.top(us, 2n+b)) == True{} : Bool}, +mv0: As.Moves(s, u0), +val: Aw.Val(s, v, row), +steps: Sp.Le(1n+A.Sh.r(t), q1),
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
  +n3 = {Equal.trans(Nat, end, A.Flat.end(g1), A.Flat.end(g3), Aw.wrote.end(f0, q, A.Sh.wd(t, b)), Equal.trans(Nat, A.Flat.end(g1), A.Flat.end(g2), A.Flat.end(g3), Aw.wrote.end(g1, 1n+q, Nt.Wd.num{a}), Aw.wrote.end(g2, 2n+q, Nt.Wd.num{i}))) : {end == A.Flat.end(g3) : Nat}}
  push.mid(q1, w, i, v, row, t, b, tw, k, es, us, w0, s, fs, ds, max, u0, xs, m, vs, c, found, cap, ends, i2, cx, bl, stay, rv, l0, len, deep, cw, fa, mv0, val, steps, rl,
    Aw.move.run(q1, w0, x, 3n+q, 0n, r, S3(u0, f0, q, t, b, a, i), g3, fs, all.move(fs, Ac.copy.all(fs, set.copies(fs, found))), Ao.flat.with(Ao.With(Ao.With(u0, g1), g2), g3), (%n3 : Ft.Cap(Sp.Pages.most(), _); cap), Equal.trans(Nat, Nat.add(List.length(&2, Nt.Wd, w0), 0n), List.length(&2, Nt.Wd, w0), r, K.add.zero(List.length(&2, Nt.Wd, w0)), l0),
      far.move(r, x, q, far), (%n3 : Sp.Le(Nat.add(r, x), _); ends.last(c, q, r, b, x, end, ends)), (%n3 : Sp.Le(Nat.add(r, 3n+q), _); L.lin([r, q, end], L.P{L.V{0n}, L.P{L.C{3n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (ends.entry(c, q, r, b, x, end, ends), Unit{}), {==})),
      Am.row.stay(r, w0, three(q, t, b, a, i), Nt.Flat.ws(f0), x, Nat.add(r, x), x, K.le.refl(x), K.le.refl(Nat.add(r, x)), far.out(r, x, q, t, b, a, i, far), l0, in), (%Equal.sym(Nat, List.length(&2, Nt.Wd, w0), r, l0) : Sp.Le(1n+_, q1); steps)))

def push.open(+q1: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +w0: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +u0: Nt.State, +xs: List<&2, A.Blk>, +m: Nat, +vs: List<&2, A.Ent>, +c: Nat, +found: Set.found(fs),
  +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(u0))), +cx: Chunked(Nt.State.flat(u0), xs, max, c, m, vs, A.Sh.r(t)), bl: Block.at(ds, b, t, k, es, us, i, w0), +stay: Ad.Stay(ds, xs),
  +rv: A.Row.is(A.Sh.r(t), row), +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat}, +deep: Sp.Le(k, Nt.Flat.depth()), cw: Counts(w, Nt.Flat.size(k)), +fa: {Nt.Nat.fits(A.Olds.top(us, 2n+b)) == True{} : Bool}, +mv0: As.Moves(s, u0), +val: Aw.Val(s, v, row), +steps: Sp.Le(1n+A.Sh.r(t), q1),
  +rl: {Alo.Log.run(q1, 3n+A.Sh.r(t), s, fs) == Nt.Res.ret{Nt.Wd.adr{c}, u0} : Nt.Res}) -> T(Set.push(), q1, L8(w, i, v, A.Olds.top(us, 2n+b), t, b, tw, Nt.Flat.size(k)), s, fs, ds, max, k, Tree.push(t, k, i, es, row)):
  (hb, more) = bl
  +bx = {(Ad.stay.has(ds, xs, b, A.Blk{t, k, es, us}, {==}, stay, hb), more) : Block.at(xs, b, t, k, es, us, i, w0)}
  push.some(q1, w, i, v, row, t, b, tw, k, es, us, w0, s, fs, ds, max, u0, xs, m, vs, c, found, cap, cx, bx, stay, rv, len, deep, cw, fa, mv0, val, steps, rl, words.of(Nt.State.flat(u0), xs, max, c, m, vs, t, k, es, us, b, i, w0, cx, bx))

def push.got(+q1: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +w0: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +found: Set.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +bl: Block.at(ds, b, t, k, es, us, i, w0),
  +rv: A.Row.is(A.Sh.r(t), row), +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat}, +deep: Sp.Le(k, Nt.Flat.depth()), cw: Counts(w, Nt.Flat.size(k)), +fa: {Nt.Nat.fits(A.Olds.top(us, 2n+b)) == True{} : Bool}, +f3: {Nt.Nat.fits(3n+A.Sh.r(t)) == True{} : Bool}, +val: Aw.Val(s, v, row), +steps: Sp.Le(1n+A.Sh.r(t), q1),
  h: Alo.Got(ds, max, 3n+A.Sh.r(t), s, Alo.Log.run(q1, 3n+A.Sh.r(t), s, fs))) -> T(Set.push(), q1, L8(w, i, v, A.Olds.top(us, 2n+b), t, b, tw, Nt.Flat.size(k)), s, fs, ds, max, k, Tree.push(t, k, i, es, row)):
  match h:
    case Tuple{+u, Tuple{mv, Inl{Tuple{e, is0}}}}:
      +r = A.Sh.r(t)
      +l0 = L8(w, i, v, A.Olds.top(us, 2n+b), t, b, tw, Nt.Flat.size(k))
      +ln = Ls(w, i, v, A.Olds.top(us, 2n+b), t, b, tw, [Nt.Wd.num{A.Olds.top(us, 2n+b)}, Nt.Wd.num{Nt.Flat.size(k)}, Nt.Wd.none{}])
      Inl{(u, (([Nt.Wd.num{3n+r}], (Nt.Wd.none{}, (u, (exps.cons(s, Rt.Add(Rt.L(5n), Rt.N(3n)), Nil{}, l0, Nt.Wd.num{3n+r}, Nil{}, add.loc(s, 5n, r, 3n, l0, {==}, f3), nil.exp(s, l0)), (e, Inl{(Ar.none.test(u, 9n, Nt.Wd.none{}, True{}, ln, {==}, {==}), Ar.ret.does(u, q1, Nt.Wd.none{}, ln, fs))}))))), (mv, is0)))}
    case Tuple{+u, Tuple{mv, Inr{Tuple{+c, Tuple{e, Tuple{+xs, Tuple{+m, Tuple{+vs, Tuple{+flat, Tuple{+hc, Tuple{room, stay0}}}}}}}}}}}:
      push.open(q1, w, i, v, row, t, b, tw, k, es, us, w0, s, fs, ds, max, u, xs, m, vs, c, found, As.flat.cap(Nt.State.flat(u), xs, max, hm, flat), (flat, (hc, room)), bl, stay0, rv, len, deep, cw, fa, mv, val, steps, e)

# The copy from the code
# ----------------------

def Facts(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +q: Nat) -> Data:
  Sp.And(Set.found(fs), Sp.And(Sp.Le(max, U32.to_nat(Sp.Pages.most())), Sp.And({Nt.State.flat(s) == f : Nt.Wd}, Sp.And({Sp.State.max(s) == max : Nat}, Sp.And(A.Flat.is(f, ds, max), Sp.And(Ac.Copy.good(t, k, i, s0, ea, Some{row}), Sp.And(Af.Source(ds, t, b, y, a, ea), Sp.And(Sp.Le(Ac.Steps(max), q), Ac.Copy.val(s, v, Some{row})))))))))

def copy.args(u: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +ls: List<&2, Nt.Wd>) -> {Nt.State.exps(u, [Rt.L(0n), Rt.L(1n), Rt.L(2n), Rt.L(4n)], Ls(w, i, v, a, t, b, tw, ls)) == Some{[w, Nt.Wd.num{i}, v, A.Sh.wd(t, b)]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      {==}

def t.copy(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +uw: Bool, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ls: List<&2, Nt.Wd>, h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1)) -> T(Set.copy(), q1, Ls(Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, ls), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row})):
  (found, (hm, (hf, (hx, (flat, (good, (from, (steps, val)))))))) = h
  +w = {Nt.Wd.arr{a, s0, k, uw} : Nt.Wd}
  t.of(Set.copy(), q1, Ls(w, i, v, a, t, b, tw, ls), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row}), Ac.Copy.run(q1, w, i, v, A.Sh.wd(t, b), s, fs),
    Ac.copy.run(q1, a, s0, k, uw, i, v, Some{row}, t, b, y, ds, ea, max, s, f, fs, set.copies(fs, found), hm, hf, hx, flat, good, from, steps, val), +o => e => ([w, Nt.Wd.num{i}, v, A.Sh.wd(t, b)], (copy.args(s, w, i, v, a, t, b, tw, ls), e)))

def facts.flat(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1)) -> A.Flat.is(Nt.State.flat(s), ds, max):
  (_, (_, (hf, (_, (flat, _))))) = h
  %Equal.sym(Nt.Wd, Nt.State.flat(s), f, hf) : A.Flat.is(_, ds, max)
  flat

def yes(-e: Maybe<&2, Bool>, +b: Bool, +c: Bool, h: {e == Some{b} : Maybe<&2, Bool>}, +t: {b == c : Bool}) -> {e == Some{c} : Maybe<&2, Bool>}:
  %t : {e == Some{_} : Maybe<&2, Bool>}
  h

# the test of a small array
def small.test(s: Nt.State, u: Nt.State, +w: Nt.Wd, +n: Nat, +ls: List<&2, Nt.Wd>, h: Cw(s, w, n)) -> {Nt.State.test(u, Nt.Test.lt{}, Rt.N(64n), Rt.Block.count(Rt.L(0n)), Con{w, ls}) == Some{Nat.is_lt(64n, n)} : Maybe<&2, Bool>}:
  match s u:
    case Nt.State{+m1, +g1, +p1, +x1, +o1} Nt.State{_, _, _, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Nt.State{m1, g1, p1, x1, o1}, Rt.Block.count(Rt.L(0n)), [w]), Some{Nt.Wd.num{n}}, h) : {Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.num{64n}}, _) == Some{Nat.is_lt(64n, n)} : Maybe<&2, Bool>}
      {==}

def t.some.go(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +uw: Bool, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ls: List<&2, Nt.Wd>, +cw: Cw(s, Nt.Wd.arr{a, s0, k, uw}, Nt.Flat.size(k)), +h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1), d: Ae.Known(Nat.is_lt(64n, Nt.Flat.size(k)))) -> T(Set.some(), q1, Ls(Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, ls), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row})):
  match d:
    case Inl{+c}:
      +l = Ls(Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, ls)
      Inl{(s, (Inl{(yes(Nt.State.test(s, Nt.Test.lt{}, Rt.N(64n), Rt.Block.count(Rt.L(0n)), l), Nat.is_lt(64n, Nt.Flat.size(k)), True{}, small.test(s, s, Nt.Wd.arr{a, s0, k, uw}, Nt.Flat.size(k), Con{Nt.Wd.num{i}, Con{v, Con{Nt.Wd.adr{a}, Con{A.Sh.wd(t, b), Con{Nt.Wd.num{A.Sh.r(t)}, Con{tw, ls}}}}}}, cw), c), Ar.ret.does(s, q1, Nt.Wd.none{}, l, fs))}, (As.moves.refl(s), facts.flat(q1, f, ds, max, a, s0, k, i, v, row, t, b, y, ea, tw, s, fs, h))))}
    case Inr{+c}:
      +l = Ls(Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, ls)
      t.map(Set.copy(), Set.some(), q1, l, l, s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row}), t.copy(q1, f, ds, max, a, s0, k, uw, i, v, row, t, b, y, ea, tw, s, fs, ls, h),
        +o => g => Inr{(yes(Nt.State.test(s, Nt.Test.lt{}, Rt.N(64n), Rt.Block.count(Rt.L(0n)), l), Nat.is_lt(64n, Nt.Flat.size(k)), False{}, small.test(s, s, Nt.Wd.arr{a, s0, k, uw}, Nt.Flat.size(k), Con{Nt.Wd.num{i}, Con{v, Con{Nt.Wd.adr{a}, Con{A.Sh.wd(t, b), Con{Nt.Wd.num{A.Sh.r(t)}, Con{tw, ls}}}}}}, cw), c), g)})

def t.some(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +uw: Bool, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ls: List<&2, Nt.Wd>, +cw: Cw(s, Nt.Wd.arr{a, s0, k, uw}, Nt.Flat.size(k)), +h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1)) -> T(Set.some(), q1, Ls(Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, ls), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row})):
  t.some.go(q1, f, ds, max, a, s0, k, uw, i, v, row, t, b, y, ea, tw, s, fs, ls, cw, h, Ae.known(Nat.is_lt(64n, Nt.Flat.size(k))))

# The tests before the push
# -------------------------

def size.exp(u: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +ls: List<&2, Nt.Wd>, +fb: {Nt.Nat.fits(1n+b) == True{} : Bool}, +f0: {Nt.Nat.fits(b) == True{} : Bool}) -> {Nt.State.exp(u, Rt.Plus(Set.b(), Rt.N(1n)), Ls(w, i, v, a, t, b, tw, ls)) == Some{Nt.Wd.adr{1n+b}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.op.at(Nt.Op.plus{}, Nt.Op.run(Nt.Op.adr{}, A.Sh.wd(t, b), Nt.Wd.none{}), Some{Nt.Wd.num{1n}}, Nt.Wd.adr{b}, Nt.Wd.num{1n}, Some{Nt.Wd.adr{1n+b}}, Ag.sh.adr(t, b, f0), {==}, Ao.plus(b, 1n, 1n+b, {==}, fb))

def size.inj(+k: Nat, +j: Nat, +lk: Sp.Le(k, Nt.Flat.depth()), +lj: Sp.Le(j, Nt.Flat.depth()), e: {Nt.Flat.size(k) == Nt.Flat.size(j) : Nat}) -> {k == j : Nat}:
  K.some.inj(Nat, k, j, Equal.trans(Maybe<&2, Nat>, Some{k}, Nt.Flat.log(24n, Nt.Flat.size(k)), Some{j}, Equal.sym(Maybe<&2, Nat>, Nt.Flat.log(24n, Nt.Flat.size(k)), Some{k}, An.log.size(24n, k, lk)),
    (%Equal.sym(Nat, Nt.Flat.size(k), Nt.Flat.size(j), e) : {Nt.Flat.log(24n, _) == Some{j} : Maybe<&2, Nat>}; An.log.size(24n, j, lj))))

def whole.test(s: Nt.State, u: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +m: Nat, +n: Nat, +z: Nat, h: Cw(s, w, z)) -> {Nt.State.test(u, Nt.Test.eq{}, Rt.Block.count(Rt.L(0n)), Rt.L(8n), Ls(w, i, v, a, t, b, tw, [Nt.Wd.num{m}, Nt.Wd.num{n}])) == Some{Nat.is_eq(z, n)} : Maybe<&2, Bool>}:
  match s u:
    case Nt.State{+m1, +g1, +p1, +x1, +o1} Nt.State{_, _, _, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Nt.State{m1, g1, p1, x1, o1}, Rt.Block.count(Rt.L(0n)), [w]), Some{Nt.Wd.num{z}}, h) : {Nt.Exp.test.run(Nt.Test.eq{}, _, Some{Nt.Wd.num{n}}) == Some{Nat.is_eq(z, n)} : Maybe<&2, Bool>}
      {==}

def newest.test(u: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +m: Nat, +fits: {Nt.Nat.fits(m) == True{} : Bool}) -> {Nt.State.test(u, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(7n)), Rt.L(3n), Ls(w, i, v, a, t, b, tw, [Nt.Wd.num{m}])) == Some{Nat.is_eq(m, a)} : Maybe<&2, Bool>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.test.at(Nt.Test.eq{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{m}), Some{Nt.Wd.adr{a}}, Nt.Wd.adr{m}, Nt.Wd.adr{a}, Some{Nat.is_eq(m, a)}, Ao.plus(0n, m, m, K.add.zero(m), fits), {==}, {==})

def facts.eq(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +s: Nt.State, +fs: List<&2, Nt.Fun>, h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1)) -> {Nt.State.flat(s) == f : Nt.Wd}:
  (_, (_, (a1, _))) = h
  a1

def vers.top(us: List<&2, A.Old>, +es: List<&2, A.Row()>, +p: Nat, +a: Nat, +ea: List<&2, A.Row()>, +e: {A.Olds.top(us, p) == a : Nat}, +h: {A.Vers.at(us, es, p, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}) -> {es == ea : List<&2, A.Row()>}:
  match us e:
    case Nil{} +e1:
      Ae.pick.yes(Nat.is_eq(p, a), es, None{}, ea, (%e1 : {Nat.is_eq(p, _) == True{} : Bool}; K.eq.refl(p)), h)
    case Con{+u, +rest} +e1:
      +z = {A.Old.adr(u) : Nat}
      Ae.pick.yes(Nat.is_eq(z, a), es, A.Vers.at(rest, A.Els.undo(es, u), p, a), ea, (%e1 : {Nat.is_eq(z, _) == True{} : Bool}; K.eq.refl(z)), h)

def zero.of(+n: Nat, s: Nat, h: Sp.Le(Nat.add(n, s), n)) -> {0n == s : Nat}:
  match s:
    case 0n:
      {==}
    case 1n+(+p):
      K.ff({0n == 1n+p : Nat}, L.lin([n, p], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{0n}}], (h, Unit{}), {==}))

def log.at(q1: Nat, +r: Nat, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Set.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +le: Sp.Le(3n+r, 11n), +steps: Sp.Le(Ac.Steps(max), q1)) ->
  Alo.Got(ds, max, 3n+r, s, Alo.Log.run(q1, 3n+r, s, fs)):
  match q1:
    case 0n:
      K.ff(Alo.Got(ds, max, 3n+r, s, Alo.Log.run(0n, 3n+r, s, fs)), L.lin([Ad2.Most(max)], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{0n}, L.P{L.V{0n}, L.C{8n}}}, L.C{0n}}], (steps, Unit{}), {==}))
    case 1n:
      K.ff(Alo.Got(ds, max, 3n+r, s, Alo.Log.run(1n, 3n+r, s, fs)), L.lin([Ad2.Most(max)], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{0n}, L.P{L.V{0n}, L.C{8n}}}, L.C{1n}}], (steps, Unit{}), {==}))
    case 2n:
      K.ff(Alo.Got(ds, max, 3n+r, s, Alo.Log.run(2n, 3n+r, s, fs)), L.lin([Ad2.Most(max)], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{0n}, L.P{L.V{0n}, L.C{8n}}}, L.C{2n}}], (steps, Unit{}), {==}))
    case 3n+(+q):
      Alo.log.run(q, 3n+r, ds, max, s, f, fs, set.log(fs, found), hm, hf, hx, flat, K.le.trans(3n+r, 11n, 4093n, le, Gn.lit.le(11, 4093, {==})),
        L.lin([max, q, A.Dir.end(ds), Ad2.Most(max), A.Flat.end(f)], L.P{L.V{0n}, L.V{2n}}, L.P{L.C{1n}, L.V{1n}}, [L.F{L.P{L.V{3n}, L.P{L.V{3n}, L.C{8n}}}, L.P{L.C{3n}, L.V{1n}}}, L.F{L.V{0n}, L.V{3n}}, L.F{L.V{2n}, L.V{4n}}, L.F{L.V{4n}, L.V{3n}}], (steps, (Ac.max.most(max), (Ar.flat.end(f, ds, max, flat), (Ad2.end.most(f, ds, max, flat), Unit{})))), {==}))

def facts.row(+t: A.Sh, +k: Nat, +i: Nat, +s0: Nat, +ea: List<&2, A.Row()>, +w: List<&2, Nt.Wd>, h: Ac.Copy.good(t, k, i, s0, ea, Some{w})) -> Sp.And(Sp.Le(1n+i, Nt.Flat.size(k)), A.Row.is(A.Sh.r(t), w)):
  (_, (a, _)) = h
  a

# what is known of the block of a version
def Block.of(+f: Nt.Wd, +ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +a: Nat, +ea: List<&2, A.Row()>) -> Data:
  Sp.And(A.Dir.has(ds, b, A.Blk{t, j, es, us}), Sp.And({A.Vers.at(us, es, 2n+b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}, Sp.And(Sp.Le(j, Nt.Flat.depth()), Sp.And({A.Els.len(es) == Nt.Flat.size(j) : Nat}, Sp.And(A.Is(Nt.Flat.ws(f), b, Nt.Wd.num{A.Olds.top(us, 2n+b)}), Sp.And(A.Is(Nt.Flat.ws(f), 1n+b, Nt.Wd.num{Nt.Flat.size(j)}), Sp.And(Sp.Le(3n+b, A.Flat.end(f)), {Nt.Nat.fits(A.Olds.top(us, 2n+b)) == True{} : Bool})))))))

def l8(+w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +j: Nat, +us: List<&2, A.Old>) -> List<&2, Nt.Wd>:
  Ls(w, i, v, a, t, b, tw, [Nt.Wd.num{A.Olds.top(us, 2n+b)}, Nt.Wd.num{Nt.Flat.size(j)}])

# the push when the array is the whole block
def t.top(+q1: Nat, +w: Nt.Wd, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +found: Set.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max),
  +steps: Sp.Le(Ac.Steps(max), q1), +val: Aw.Val(s, v, row), +cw: Cw(s, w, Nt.Flat.size(k)), +rv: A.Row.is(A.Sh.r(t), row), +rs: Sp.Le(A.Sh.r(t), 8n), +has: A.Dir.has(ds, b, A.Blk{t, k, es, us}), +deep: Sp.Le(k, Nt.Flat.depth()), +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat}, +ft: {Nt.Nat.fits(A.Olds.top(us, 2n+b)) == True{} : Bool}, +lt: Sp.Le(1n+i, Nt.Flat.size(k)), g: Hp.Ex(A.Row(), x => {A.Els.get(es, i) == Some{x} : Maybe<&2, A.Row()>})) ->
  T(Set.push(), q1, l8(w, i, v, A.Olds.top(us, 2n+b), t, b, tw, k, us), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, 0n, es, Some{row})):
  (+w0, get0) = g
  +get = {get0 : {A.Els.get(es, i) == Some{w0} : Maybe<&2, A.Row()>}}
  +r = A.Sh.r(t)
  push.got(q1, w, i, v, row, t, b, tw, k, es, us, w0, s, fs, ds, max, found, hm, (has, (get, lt)), rv, len, deep, +u => +ls => cw.of(s, u, w, Nt.Flat.size(k), ls, cw), ft, Ft.fits.le(3n+r, 11, rs), val, L.lin([r, q1], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.V{0n}, L.C{8n}}, L.F{L.C{12n}, L.V{1n}}], (rs, (An2.some.steps(max, q1, f, ds, flat, steps), Unit{})), {==}),
    log.at(q1, r, ds, max, s, f, fs, found, hm, hf, hx, flat, rs, steps))

# the push when the version is the newest one of its block and the array is the whole block
def t.push(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +uw: Bool, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>,
  +h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1), +cw: Cw(s, Nt.Wd.arr{a, s0, k, uw}, Nt.Flat.size(k)), +bl: Block.of(f, ds, t, b, j, es, us, a, ea), +ev: {A.Olds.top(us, 2n+b) == a : Nat}, +ek: {j == k : Nat}) -> T(Set.push(), q1, l8(Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, j, us), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row})):
  (+found, (+hm, (+hf, (+hx, (+flat, (+good, (_, (+steps, (_, val0))))))))) = h
  (+has, (+at, (+dj, (+len, (_, (_, (_, ft0))))))) = bl
  +val = {val0 : Aw.Val(s, v, row)}
  +ft = {ft0 : {Nt.Nat.fits(A.Olds.top(us, 2n+b)) == True{} : Bool}}
  +w = {Nt.Wd.arr{a, s0, k, uw} : Nt.Wd}
  +n = Nt.Flat.size(j)
  +p = {2n+b : Nat}
  +ro = {facts.row(t, k, i, s0, ea, row, good) : Sp.And(Sp.Le(1n+i, Nt.Flat.size(k)), A.Row.is(A.Sh.r(t), row))}
  +ee = {vers.top(us, es, p, a, ea, ev, at) : {es == ea : List<&2, A.Row()>}}
  +kj = {Equal.sym(Nat, j, k, ek) : {k == j : Nat}}
  +lt = {(%kj : Sp.Le(1n+i, Nt.Flat.size(_)); L.fst(Sp.Le(1n+i, Nt.Flat.size(k)), A.Row.is(A.Sh.r(t), row), ro)) : Sp.Le(1n+i, n)}
  +le = {(%kj : Sp.Le(Nat.add(Nt.Flat.size(_), s0), A.Els.len(ea)); Ac.good.le(t, k, i, s0, ea, Some{row}, good)) : Sp.Le(Nat.add(n, s0), A.Els.len(ea))}
  +e0 = {zero.of(n, s0, (%len : Sp.Le(Nat.add(n, s0), _); %Equal.sym(List<&2, A.Row()>, es, ea, ee) : Sp.Le(Nat.add(n, s0), A.Els.len(_)); le)) : {0n == s0 : Nat}}
  +cj = {(%kj : Cw(s, w, Nt.Flat.size(_)); cw) : Cw(s, w, n)}
  +rs = {L.snd(Sp.Le(1n, A.Sh.r(t)), Sp.Le(A.Sh.r(t), 8n), Ad2.sh.most(t, Ac.good.sh(t, k, i, s0, ea, Some{row}, good))) : Sp.Le(A.Sh.r(t), 8n)}
  %ek : T(Set.push(), q1, l8(w, i, v, a, t, b, tw, j, us), s, fs, ds, max, _, Ac.Copy.tree(t, _, i, s0, ea, Some{row}))
  %e0 : T(Set.push(), q1, l8(w, i, v, a, t, b, tw, j, us), s, fs, ds, max, j, Ac.Copy.tree(t, j, i, _, ea, Some{row}))
  %ee : T(Set.push(), q1, l8(w, i, v, a, t, b, tw, j, us), s, fs, ds, max, j, Ac.Copy.tree(t, j, i, 0n, _, Some{row}))
  %ev : T(Set.push(), q1, l8(w, i, v, _, t, b, tw, j, us), s, fs, ds, max, j, Ac.Copy.tree(t, j, i, 0n, es, Some{row}))
  t.top(q1, w, f, ds, max, i, v, row, t, b, tw, s, fs, j, es, us, found, hm, hf, hx, flat, steps, val, cj, L.snd(Sp.Le(1n+i, Nt.Flat.size(k)), A.Row.is(A.Sh.r(t), row), ro), rs, has, dj, len, ft, lt, Ae.get.some(es, i, (%Equal.sym(Nat, A.Els.len(es), n, len) : Sp.Le(1n+i, _); lt)))

def t.whole(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +uw: Bool, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>,
  +h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1), +cw: Cw(s, Nt.Wd.arr{a, s0, k, uw}, Nt.Flat.size(k)), +bl: Block.of(f, ds, t, b, j, es, us, a, ea), +ev: {A.Olds.top(us, 2n+b) == a : Nat}, +dk: Sp.Le(k, Nt.Flat.depth()), +dj: Sp.Le(j, Nt.Flat.depth()), d: Ae.Known(Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j)))) -> T(Set.whole(), q1, l8(Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, j, us), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row})):
  match d:
    case Inl{+c1}:
      +l = l8(Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, j, us)
      t.map(Set.push(), Set.whole(), q1, l, l, s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row}), t.push(q1, f, ds, max, a, s0, k, uw, i, v, row, t, b, y, ea, tw, s, fs, j, es, us, h, cw, bl, ev, size.inj(j, k, dj, dk, Equal.sym(Nat, Nt.Flat.size(k), Nt.Flat.size(j), K.eq.nat(Nt.Flat.size(k), Nt.Flat.size(j), c1)))),
        +o => g => Inl{(yes(Nt.State.test(s, Nt.Test.eq{}, Rt.Block.count(Rt.L(0n)), Rt.L(8n), l), Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j)), True{}, whole.test(s, s, Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, A.Olds.top(us, 2n+b), Nt.Flat.size(j), Nt.Flat.size(k), cw), c1), g)})
    case Inr{+c1}:
      +l = l8(Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, j, us)
      t.map(Set.some(), Set.whole(), q1, l, l, s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row}), t.some(q1, f, ds, max, a, s0, k, uw, i, v, row, t, b, y, ea, tw, s, fs, [Nt.Wd.num{A.Olds.top(us, 2n+b)}, Nt.Wd.num{Nt.Flat.size(j)}], cw, h),
        +o => g => Inr{(yes(Nt.State.test(s, Nt.Test.eq{}, Rt.Block.count(Rt.L(0n)), Rt.L(8n), l), Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j)), False{}, whole.test(s, s, Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, A.Olds.top(us, 2n+b), Nt.Flat.size(j), Nt.Flat.size(k), cw), c1), g)})

def t.newest(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +uw: Bool, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>,
  +h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1), +cw: Cw(s, Nt.Wd.arr{a, s0, k, uw}, Nt.Flat.size(k)), +bl: Block.of(f, ds, t, b, j, es, us, a, ea), +dk: Sp.Le(k, Nt.Flat.depth()), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), d: Ae.Known(Nat.is_eq(A.Olds.top(us, 2n+b), a))) -> T(Set.newest(), q1, Ls(Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, [Nt.Wd.num{A.Olds.top(us, 2n+b)}]), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row})):
  match bl d:
    case Tuple{+has, Tuple{+at, Tuple{+dj, Tuple{+len, Tuple{+top, Tuple{+size, Tuple{+hi, +ft}}}}}}} Inl{+c1}:
      +u = A.Olds.top(us, 2n+b)
      +n = Nt.Flat.size(j)
      +end = A.Flat.end(f)
      +w = {Nt.Wd.arr{a, s0, k, uw} : Nt.Wd}
      +l = Ls(w, i, v, a, t, b, tw, [Nt.Wd.num{u}])
      +hf = {facts.eq(q1, f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, h) : {Nt.State.flat(s) == f : Nt.Wd}}
      t.map(Set.whole(), Set.newest(), q1, l8(w, i, v, a, t, b, tw, j, us), l, s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row}), t.whole(q1, f, ds, max, a, s0, k, uw, i, v, row, t, b, y, ea, tw, s, fs, j, es, us, h, cw, (has, (at, (dj, (len, (top, (size, (hi, ft))))))), K.eq.nat(u, a, c1), dk, dj, Ae.known(Nat.is_eq(Nt.Flat.size(k), n))),
        +o => g => Inl{(yes(Nt.State.test(s, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(7n)), Rt.L(3n), l), Nat.is_eq(u, a), True{}, newest.test(s, w, i, v, a, t, b, tw, u, ft), c1), (Nt.Wd.num{n}, (Ao.fetch(s, f, Nt.State.exp(s, Rt.Plus(Set.b(), Rt.N(1n)), l), 1n+b, Nt.Wd.num{n}, hf, size.exp(s, w, i, v, a, t, b, tw, [Nt.Wd.num{u}], Ft.below(1n+b, end, c, L.lin([b, end], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (hi, Unit{}), {==})), Ft.below(b, end, c, L.lin([b, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (hi, Unit{}), {==}))), L.lin([b, end], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (hi, Unit{}), {==}), size), g)))})
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, ft0}}}}}}} Inr{+c1}:
      +ft = {ft0 : {Nt.Nat.fits(A.Olds.top(us, 2n+b)) == True{} : Bool}}
      +l = Ls(Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, [Nt.Wd.num{A.Olds.top(us, 2n+b)}])
      t.map(Set.some(), Set.newest(), q1, l, l, s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row}), t.some(q1, f, ds, max, a, s0, k, uw, i, v, row, t, b, y, ea, tw, s, fs, [Nt.Wd.num{A.Olds.top(us, 2n+b)}], cw, h),
        +o => g => Inr{(yes(Nt.State.test(s, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(7n)), Rt.L(3n), l), Nat.is_eq(A.Olds.top(us, 2n+b), a), False{}, newest.test(s, Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, A.Olds.top(us, 2n+b), ft), c1), g)})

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
      Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, l => Con{x, l}, Fw.App(Nt.Wds.snoc(rest, y), zs), Fw.App(rest, Con{y, zs}), fw.app.snoc(rest, y, zs))

def fw.app.nil(xs: List<&2, Nt.Wd>) -> {Fw.App(xs, Nil{}) == xs : List<&2, Nt.Wd>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, l => Con{x, l}, Fw.App(rest, Nil{}), rest, fw.app.nil(rest))

def fw.get.app(xs: List<&2, Nt.Wd>, +ys: List<&2, Nt.Wd>, n: Nat, +y: Nt.Wd, h: {Nt.Wds.get(xs, n) == Some{y} : Maybe<&2, Nt.Wd>}) -> {Nt.Wds.get(Fw.App(xs, ys), n) == Some{y} : Maybe<&2, Nt.Wd>}:
  match xs n:
    case Nil{} _:
      K.none.some(Nt.Wd, {Nt.Wds.get(Fw.App(Nil{}, ys), n) == Some{y} : Maybe<&2, Nt.Wd>}, y, h)
    case Con{_, _} 0n:
      h
    case Con{_, +rest} 1n+(+p):
      fw.get.app(rest, ys, p, y, h)

def fw.get.snoc(xs: List<&2, Nt.Wd>, +z: Nt.Wd, n: Nat, +y: Nt.Wd, h: {Nt.Wds.get(xs, n) == Some{y} : Maybe<&2, Nt.Wd>}) -> {Nt.Wds.get(Nt.Wds.snoc(xs, z), n) == Some{y} : Maybe<&2, Nt.Wd>}:
  match xs n:
    case Nil{} _:
      K.none.some(Nt.Wd, {Nt.Wds.get(Nt.Wds.snoc(Nil{}, z), n) == Some{y} : Maybe<&2, Nt.Wd>}, y, h)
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

def fw.len.snoc(xs: List<&2, Nt.Wd>, +z: Nt.Wd) -> {List.length(&2, Nt.Wd, Nt.Wds.snoc(xs, z)) == 1n+List.length(&2, Nt.Wd, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Nt.Wd, Nt.Wds.snoc(rest, z)), 1n+List.length(&2, Nt.Wd, rest), fw.len.snoc(rest, z))

# the local i of the locals ls, i of them, after one more
def fw.get.new(+ls: List<&2, Nt.Wd>, +z: Nt.Wd, +i: Nat, hl: {List.length(&2, Nt.Wd, ls) == i : Nat}) -> {Nt.Wds.get(Nt.Wds.snoc(ls, z), i) == Some{z} : Maybe<&2, Nt.Wd>}:
  %hl : {Nt.Wds.get(Nt.Wds.snoc(ls, z), _) == Some{z} : Maybe<&2, Nt.Wd>}
  fw.get.end(ls, z)

def fw.len.new(+ls: List<&2, Nt.Wd>, +z: Nt.Wd, +i: Nat, hl: {List.length(&2, Nt.Wd, ls) == i : Nat}) -> {List.length(&2, Nt.Wd, Nt.Wds.snoc(ls, z)) == 1n+i : Nat}:
  Equal.trans(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(ls, z)), 1n+List.length(&2, Nt.Wd, ls), 1n+i, fw.len.snoc(ls, z), Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Nt.Wd, ls), i, hl))

def fw.add.three(+j: Nat, +q: Nat) -> {Nat.add(3n+j, q) == Nat.add(j, 3n+q) : Nat}:
  +a = {K.add.succ(j, 2n+q) : {Nat.add(j, 3n+q) == 1n+Nat.add(j, 2n+q) : Nat}}
  +b = {K.add.succ(j, 1n+q) : {Nat.add(j, 2n+q) == 1n+Nat.add(j, 1n+q) : Nat}}
  +c = {K.add.succ(j, q) : {Nat.add(j, 1n+q) == 1n+Nat.add(j, q) : Nat}}
  +bc = {Equal.trans(Nat, Nat.add(j, 2n+q), 1n+Nat.add(j, 1n+q), 2n+Nat.add(j, q), b, Equal.cong(Nat, Nat, n => 1n+n, Nat.add(j, 1n+q), 1n+Nat.add(j, q), c)) : {Nat.add(j, 2n+q) == 2n+Nat.add(j, q) : Nat}}
  Equal.sym(Nat, Nat.add(j, 3n+q), 3n+Nat.add(j, q), Equal.trans(Nat, Nat.add(j, 3n+q), 1n+Nat.add(j, 2n+q), 3n+Nat.add(j, q), a, Equal.cong(Nat, Nat, n => 1n+n, Nat.add(j, 2n+q), 2n+Nat.add(j, q), bc)))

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
      %hf : Aw.Has(_, Nil{}, Nt.State.flat(s))
      ({==}, {==})
    case Con{+y, +rest}:
      +g = Ao.Wrote(f, x, y)
      fw.mv.has(rest, Ao.With(s, g), g, 1n+x, Ao.flat.with(s, g))

# the words w, at ea from the word j on, move to 3+qa: the locals el and ql have these addresses, and the local i is the next one
def fw.move.does(k: Nat, w: List<&2, Nt.Wd>, +j: Nat, +i: Nat, +el: Nat, +ql: Nat, +ea: Nat, +qa: Nat, +r: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, c: Nt.Ins, +q1: Nat, +o: Nt.Res,
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +len: {List.length(&2, Nt.Wd, w) == k : Nat}, +sum: {Nat.add(List.length(&2, Nt.Wd, w), j) == r : Nat},
  +far: Sp.Alt(Sp.Le(Nat.add(r, ea), 3n+qa), Sp.Le(Nat.add(r, 3n+qa), ea)), +top: Sp.Le(Nat.add(r, ea), A.Flat.end(f)), +hi: Sp.Le(Nat.add(r, 3n+qa), A.Flat.end(f)), +in: A.Row.in(w, Nt.Flat.ws(f), Nat.add(j, ea)),
  +he: {Nt.Wds.get(ls, el) == Some{Nt.Wd.adr{ea}} : Maybe<&2, Nt.Wd>}, +hq: {Nt.Wds.get(ls, ql) == Some{Nt.Wd.adr{qa}} : Maybe<&2, Nt.Wd>}, +hl: {List.length(&2, Nt.Wd, ls) == i : Nat},
  g: D.Does(c, q1, Fw.App(ls, w), Fw.Mv(w, s, f, Nat.add(j, 3n+qa)), fs, o)) -> D.Does(Rt.Set.move(k, j, i, Rt.L(el), Rt.L(ql), c), q1, ls, s, fs, o):
  match k w in:
    case 0n Nil{} _:
      %fw.app.nil(ls) : D.Does(c, q1, _, s, fs, o)
      g
    case 0n Con{+y, +rest} _:
      K.zero.succ(D.Does(c, q1, ls, s, fs, o), List.length(&2, Nt.Wd, rest), Equal.sym(Nat, 1n+List.length(&2, Nt.Wd, rest), 0n, len))
    case 1n+(+p) Nil{} _:
      K.zero.succ(D.Does(Rt.Set.move(1n+p, j, i, Rt.L(el), Rt.L(ql), c), q1, ls, s, fs, o), p, len)
    case 1n+(+p) Con{+y, +rest} Tuple{+has, +more}:
      +n = List.length(&2, Nt.Wd, rest)
      +end = A.Flat.end(f)
      +x = Nat.add(j, 3n+qa)
      +g1 = Ao.Wrote(f, x, y)
      +t1 = Ao.With(s, g1)
      +l1 = Nt.Wds.snoc(ls, y)
      +le = {L.le.eq(1n+Nat.add(n, j), r, sum) : Sp.Le(1n+Nat.add(n, j), r)}
      +ir = {L.lin([j, r, n], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{1n}, L.P{L.V{2n}, L.V{0n}}}, L.V{1n}}], (le, Unit{}), {==}) : Sp.Le(1n+j, r)}
      +ia = {L.lin([j, ea, r, end], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.F{L.P{L.V{2n}, L.V{1n}}, L.V{3n}}], (ir, (top, Unit{})), {==}) : Ao.In(f, Nat.add(j, ea))}
      +ix = {L.lin([j, 3n+qa, r, end], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.F{L.P{L.V{2n}, L.V{1n}}, L.V{3n}}], (ir, (hi, Unit{})), {==}) : Ao.In(f, x)}
      +fa = {Ft.below(Nat.add(j, ea), end, cap, K.le.trans(Nat.add(j, ea), 1n+Nat.add(j, ea), end, L.le.up(1n, Nat.add(j, ea)), ia)) : {Nt.Nat.fits(Nat.add(j, ea)) == True{} : Bool}}
      +fx = {Ft.below(x, end, cap, K.le.trans(x, 1n+x, end, L.le.up(1n, x), ix)) : {Nt.Nat.fits(x) == True{} : Bool}}
      +ex = {(%fw.add.three(j, qa) : {Nt.State.exp(s, Rt.Plus(Rt.L(ql), Rt.N(3n+j)), l1) == Some{Nt.Wd.adr{_}} : Maybe<&2, Nt.Wd>};
        plus.loc(s, ql, qa, 3n+j, l1, fw.get.snoc(ls, y, ql, Nt.Wd.adr{qa}, hq), (%Equal.sym(Nat, Nat.add(3n+j, qa), x, fw.add.three(j, qa)) : {Nt.Nat.fits(_) == True{} : Bool}; fx))) :
        {Nt.State.exp(s, Rt.Plus(Rt.L(ql), Rt.N(3n+j)), l1) == Some{Nt.Wd.adr{x}} : Maybe<&2, Nt.Wd>}}
      +e1 = {(%Aw.wrote.end(f, x, y) : Ft.Cap(Sp.Pages.most(), _); cap) : Ft.Cap(Sp.Pages.most(), A.Flat.end(g1))}
      (y, (Ao.fetch(s, f, Nt.State.exp(s, Rt.Plus(Rt.L(el), Rt.N(j)), ls), Nat.add(j, ea), y, hf, plus.loc(s, el, ea, j, ls, he, fa), ia, has),
        (y, (t1, (loc.exp(s, i, l1, y, fw.get.new(ls, y, i, hl)), (Ao.store(s, f, Nt.State.exp(s, Rt.Plus(Rt.L(ql), Rt.N(3n+j)), l1), x, y, hf, ex, ix),
          fw.move.does(p, rest, 1n+j, 1n+i, el, ql, ea, qa, r, l1, t1, g1, fs, c, q1, o, Ao.flat.with(s, g1), e1, K.succ.inj(n, p, len), Equal.trans(Nat, Nat.add(n, 1n+j), 1n+Nat.add(n, j), r, K.add.succ(n, j), sum), far,
            (%Aw.wrote.end(f, x, y) : Sp.Le(Nat.add(r, ea), _); top), (%Aw.wrote.end(f, x, y) : Sp.Le(Nat.add(r, 3n+qa), _); hi),
            Am.row.out(rest, [Am.Put{x, y}], Nt.Flat.ws(f), 1n+Nat.add(j, ea), Nat.add(n, 1n+Nat.add(j, ea)), 1n+Nat.add(j, ea), K.le.refl(1n+Nat.add(j, ea)), K.le.refl(Nat.add(n, 1n+Nat.add(j, ea))),
              (Aw.move.apart(j, 3n+qa, n, ea, r, le, ir, far), Unit{}), more),
            fw.get.snoc(ls, y, el, Nt.Wd.adr{ea}, he), fw.get.snoc(ls, y, ql, Nt.Wd.adr{qa}, hq), fw.len.new(ls, y, i, hl),
            (%Equal.sym(List<&2, Nt.Wd>, Fw.App(Nt.Wds.snoc(ls, y), rest), Fw.App(ls, Con{y, rest}), fw.app.snoc(ls, y, rest)) : D.Does(c, q1, _, Fw.Mv(rest, t1, g1, 1n+x), fs, o); g))))))))

# the words w are the locals from n on
def Fw.Locs(+ls: List<&2, Nt.Wd>, +n: Nat, w: List<&2, Nt.Wd>) -> Data:
  match w:
    case Nil{}:
      Unit
    case Con{+y, rest}:
      Sp.And({Nt.Wds.get(ls, n) == Some{y} : Maybe<&2, Nt.Wd>}, Fw.Locs(ls, 1n+n, rest))

# the words w, the locals from 7+j on, go to ea from the word j on: the local el has ea
def fw.put.does(k: Nat, w: List<&2, Nt.Wd>, +j: Nat, +el: Nat, +ea: Nat, +r: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, c: Nt.Ins, +q1: Nat, +o: Nt.Res,
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +len: {List.length(&2, Nt.Wd, w) == k : Nat}, +sum: {Nat.add(List.length(&2, Nt.Wd, w), j) == r : Nat},
  +top: Sp.Le(Nat.add(r, ea), A.Flat.end(f)), +he: {Nt.Wds.get(ls, el) == Some{Nt.Wd.adr{ea}} : Maybe<&2, Nt.Wd>}, +hw: Fw.Locs(ls, 7n+j, w),
  g: D.Does(c, q1, ls, Fw.Mv(w, s, f, Nat.add(j, ea)), fs, o)) -> D.Does(Rt.Set.put(k, j, Rt.L(el), c), q1, ls, s, fs, o):
  match k w hw:
    case 0n Nil{} _:
      g
    case 0n Con{+y, +rest} _:
      K.zero.succ(D.Does(c, q1, ls, s, fs, o), List.length(&2, Nt.Wd, rest), Equal.sym(Nat, 1n+List.length(&2, Nt.Wd, rest), 0n, len))
    case 1n+(+p) Nil{} _:
      K.zero.succ(D.Does(Rt.Set.put(1n+p, j, Rt.L(el), c), q1, ls, s, fs, o), p, len)
    case 1n+(+p) Con{+y, +rest} Tuple{+hy, +more}:
      +n = List.length(&2, Nt.Wd, rest)
      +end = A.Flat.end(f)
      +x = Nat.add(j, ea)
      +g1 = Ao.Wrote(f, x, y)
      +t1 = Ao.With(s, g1)
      +le = {L.le.eq(1n+Nat.add(n, j), r, sum) : Sp.Le(1n+Nat.add(n, j), r)}
      +ir = {L.lin([j, r, n], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{1n}, L.P{L.V{2n}, L.V{0n}}}, L.V{1n}}], (le, Unit{}), {==}) : Sp.Le(1n+j, r)}
      +ix = {L.lin([j, ea, r, end], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.F{L.P{L.V{2n}, L.V{1n}}, L.V{3n}}], (ir, (top, Unit{})), {==}) : Ao.In(f, x)}
      +fx = {Ft.below(x, end, cap, K.le.trans(x, 1n+x, end, L.le.up(1n, x), ix)) : {Nt.Nat.fits(x) == True{} : Bool}}
      +e1 = {(%Aw.wrote.end(f, x, y) : Ft.Cap(Sp.Pages.most(), _); cap) : Ft.Cap(Sp.Pages.most(), A.Flat.end(g1))}
      (y, (t1, (loc.exp(s, 7n+j, ls, y, hy), (Ao.store(s, f, Nt.State.exp(s, Rt.Plus(Rt.L(el), Rt.N(j)), ls), x, y, hf, plus.loc(s, el, ea, j, ls, he, fx), ix),
        fw.put.does(p, rest, 1n+j, el, ea, r, ls, t1, g1, fs, c, q1, o, Ao.flat.with(s, g1), e1, K.succ.inj(n, p, len), Equal.trans(Nat, Nat.add(n, 1n+j), 1n+Nat.add(n, j), r, K.add.succ(n, j), sum),
          (%Aw.wrote.end(f, x, y) : Sp.Le(Nat.add(r, ea), _); top), he, more, g)))))

# the test of Rt.array.fine on the local i
def fw.scalar.loc(s: Nt.State, ls: List<&2, Nt.Wd>, i: Nat, +y: Nt.Wd, h: {Nt.Wds.get(ls, i) == Some{y} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.test(s, Nt.Test.nil{}, Sl.Exp.scalar(Rt.L(i), Rt.W(Nt.Wd.rfl{})), Sl.Exp.any(), ls) == Ash.Scalar.test(y) : Maybe<&2, Bool>}:
  match s ls i:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nil{} _:
      K.none.some(Nt.Wd, {Nt.State.test(Nt.State{m, gs, pages, max, oks}, Nt.Test.nil{}, Sl.Exp.scalar(Rt.L(i), Rt.W(Nt.Wd.rfl{})), Sl.Exp.any(), Nil{}) == Ash.Scalar.test(y) : Maybe<&2, Bool>}, y, h)
    case Nt.State{+m, +gs, +pages, +max, +oks} Con{+x, +rest} 0n:
      %K.some.inj(Nt.Wd, x, y, h) : {Nt.State.test(Nt.State{m, gs, pages, max, oks}, Nt.Test.nil{}, Sl.Exp.scalar(Rt.L(0n), Rt.W(Nt.Wd.rfl{})), Sl.Exp.any(), Con{x, rest}) == Ash.Scalar.test(_) : Maybe<&2, Bool>}
      {==}
    case Nt.State{+m, +gs, +pages, +max, +oks} Con{_, +rest} 1n+(+p):
      fw.scalar.loc(Nt.State{m, gs, pages, max, oks}, rest, p, y, h)

# the field j of the cell whose address a is in the local 6
def fw.load.loc(s: Nt.State, +ls: List<&2, Nt.Wd>, +a: Nat, +j: Nat, +y: Nt.Wd, +h6: {Nt.Wds.get(ls, 6n) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}, +fx: {Nt.Nat.fits(Nat.add(j, a)) == True{} : Bool},
  h: {Aw.State.at(s, Nat.add(j, a)) == Some{y} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(s, Nt.Exp.load{Rt.Plus(Rt.L(6n), Rt.N(j)), 0n}, ls) == Some{y} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Nt.State{m, gs, pages, max, oks}, Rt.Plus(Rt.L(6n), Rt.N(j)), ls), Some{Nt.Wd.adr{Nat.add(j, a)}}, plus.loc(Nt.State{m, gs, pages, max, oks}, 6n, a, j, ls, h6, fx)) :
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
      yes(Unit{}, +o => d => (%fw.app.nil(ls) : D.Does(c, q1, _, s, fs, o); d))
    case 0n Con{+y, +rest} _ _ _:
      K.zero.succ(G, List.length(&2, Nt.Wd, rest), Equal.sym(Nat, 1n+List.length(&2, Nt.Wd, rest), 0n, len))
    case 1n+(+p) Nil{} _ _ _:
      K.zero.succ(G, p, len)
    case 1n+(+p) Con{+y, +rest} Tuple{Tuple{+fy, +at}, +more} Tuple{+val, +vs} Tuple{Inr{+e}, _}:
      +l1 = Nt.Wds.snoc(ls, y)
      +ts = {Equal.trans(Maybe<&2, Bool>, Nt.State.test(s, Nt.Test.nil{}, Sl.Exp.scalar(Rt.L(7n+j), Rt.W(Nt.Wd.rfl{})), Sl.Exp.any(), l1), Ash.Scalar.test(y), Some{Bool.not(A.Wd.is_scalar(y))},
        fw.scalar.loc(s, l1, 7n+j, y, fw.get.new(ls, y, 7n+j, hl)), Ash.scalar.test(y, val)) : {Nt.State.test(s, Nt.Test.nil{}, Sl.Exp.scalar(Rt.L(7n+j), Rt.W(Nt.Wd.rfl{})), Sl.Exp.any(), l1) == Some{Bool.not(A.Wd.is_scalar(y))} : Maybe<&2, Bool>}}
      no((y, (fw.load.loc(s, ls, a, j, y, h6, fy, at), Inl{((%e : {Nt.State.test(s, Nt.Test.nil{}, Sl.Exp.scalar(Rt.L(7n+j), Rt.W(Nt.Wd.rfl{})), Sl.Exp.any(), l1) == Some{Bool.not(_)} : Maybe<&2, Bool>}; ts), Ar.ret.does(s, q1, Nt.Wd.none{}, l1, fs))})))
    case 1n+(+p) Con{+y, +rest} Tuple{Tuple{+fy, +at}, +more} Tuple{+val, +vs} Tuple{Inl{+e}, +ks}:
      +l1 = Nt.Wds.snoc(ls, y)
      +ly = fw.load.loc(s, ls, a, j, y, h6, fy, at)
      +ts = {Equal.trans(Maybe<&2, Bool>, Nt.State.test(s, Nt.Test.nil{}, Sl.Exp.scalar(Rt.L(7n+j), Rt.W(Nt.Wd.rfl{})), Sl.Exp.any(), l1), Ash.Scalar.test(y), Some{Bool.not(A.Wd.is_scalar(y))},
        fw.scalar.loc(s, l1, 7n+j, y, fw.get.new(ls, y, 7n+j, hl)), Ash.scalar.test(y, val)) : {Nt.State.test(s, Nt.Test.nil{}, Sl.Exp.scalar(Rt.L(7n+j), Rt.W(Nt.Wd.rfl{})), Sl.Exp.any(), l1) == Some{Bool.not(A.Wd.is_scalar(y))} : Maybe<&2, Bool>}}
      +tf = {(%e : {Nt.State.test(s, Nt.Test.nil{}, Sl.Exp.scalar(Rt.L(7n+j), Rt.W(Nt.Wd.rfl{})), Sl.Exp.any(), l1) == Some{Bool.not(_)} : Maybe<&2, Bool>}; ts) : {Nt.State.test(s, Nt.Test.nil{}, Sl.Exp.scalar(Rt.L(7n+j), Rt.W(Nt.Wd.rfl{})), Sl.Exp.any(), l1) == Some{False{}} : Maybe<&2, Bool>}}
      fw.fine.run(G, p, rest, 1n+j, a, l1, s, fs, c, q1, fw.len.new(ls, y, 7n+j, hl), fw.get.snoc(ls, y, 6n, Nt.Wd.adr{a}, h6), K.succ.inj(List.length(&2, Nt.Wd, rest), p, len), more, vs, ks,
        rf => go => yes((e, rf), +o => d => (y, (ly, Inr{(tf, go(o, (%Equal.sym(List<&2, Nt.Wd>, Fw.App(Nt.Wds.snoc(ls, y), rest), Fw.App(ls, Con{y, rest}), fw.app.snoc(ls, y, rest)) : D.Does(c, q1, _, s, fs, o); d)))}))),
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
  {Nt.Wds.get(Nt.Wds.snoc(Nt.Wds.snoc(Nt.Wds.snoc(Nt.Wds.snoc(ls, a1), a2), a3), a4), n) == Some{y} : Maybe<&2, Nt.Wd>}:
  fw.get.snoc(Nt.Wds.snoc(Nt.Wds.snoc(Nt.Wds.snoc(ls, a1), a2), a3), a4, n, y, fw.get.snoc(Nt.Wds.snoc(Nt.Wds.snoc(ls, a1), a2), a3, n, y, fw.get.snoc(Nt.Wds.snoc(ls, a1), a2, n, y, fw.get.snoc(ls, a1, n, y, h))))

# the block of the shape in the local 4
def fw.b.exp(u: Nt.State, +ls: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +h4: {Nt.Wds.get(ls, 4n) == Some{A.Sh.wd(t, b)} : Maybe<&2, Nt.Wd>}, +fb: {Nt.Nat.fits(b) == True{} : Bool}) ->
  {Nt.State.exp(u, Set.b(), ls) == Some{Nt.Wd.adr{b}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.op.at(Nt.Op.adr{}, Nt.Wds.get(ls, 4n), Some{Nt.Wd.none{}}, A.Sh.wd(t, b), Nt.Wd.none{}, Some{Nt.Wd.adr{b}}, h4, {==}, Ag.sh.adr(t, b, fb))

# the element i of r fields of the block at b
def fw.el.exp(u: Nt.State, +ls: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +r: Nat, +i: Nat, +h4: {Nt.Wds.get(ls, 4n) == Some{A.Sh.wd(t, b)} : Maybe<&2, Nt.Wd>}, +h1: {Nt.Wds.get(ls, 1n) == Some{Nt.Wd.num{i}} : Maybe<&2, Nt.Wd>},
  +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +in: Sp.Le(Ag.Place(r, i, b), end), +fb: {Nt.Nat.fits(b) == True{} : Bool}) ->
  {Nt.State.exp(u, Rt.Block.at(Set.b(), Rt.N(r), Rt.L(1n)), ls) == Some{Nt.Wd.adr{Ag.Place(r, i, b)}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      Ag.place.exp(Nt.State.exp(Nt.State{m, gs, pages, max, oks}, Set.b(), ls), Some{Nt.Wd.num{r}}, Nt.Wds.get(ls, 1n), r, b, i, fw.b.exp(Nt.State{m, gs, pages, max, oks}, ls, t, b, h4, fb), {==}, h1, end, c, in)

# the new version of the array
def fw.ret.exp(u: Nt.State, +w: Nt.Wd, +l0: List<&2, Nt.Wd>, +j: Nat, +q: Nat, +k: Nat, +deep: Sp.Le(k, Nt.Flat.depth()), +f8: {Nt.Nat.fits8(q) == True{} : Bool},
  +h: {Nt.Wds.get(l0, j) == Some{Nt.Wd.adr{q}} : Maybe<&2, Nt.Wd>}, cw: Counts(w, Nt.Flat.size(k))) ->
  {Nt.State.exp(u, Nt.Exp.op{Nt.Op.arr{}, Rt.L(1n+j), Rt.Block.count(Rt.L(0n))}, Con{w, l0}) == Some{Nt.Wd.arr{q, 0n, k, True{}}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{+m1, +g1, +p1, +x1, +o1}:
      +u1 = {Nt.State{m1, g1, p1, x1, o1} : Nt.State}
      +e2 = cw(u1, l0)
      Ao.op.at(Nt.Op.arr{}, Nt.Wds.get(l0, j), Nt.State.exp(u1, Rt.Block.count(Rt.L(0n)), Con{w, l0}), Nt.Wd.adr{q}, Nt.Wd.num{Nt.Flat.size(k)}, Some{Nt.Wd.arr{q, 0n, k, True{}}}, h, e2, An.whole(q, k, deep, f8))

def fw.with.end(u: Nt.State, +g: Nt.Wd) -> {A.Flat.end(Nt.State.flat(Ao.With(u, g))) == A.Flat.end(g) : Nat}:
  Equal.cong(Nt.Wd, Nat, f => A.Flat.end(f), Nt.State.flat(Ao.With(u, g)), g, Ao.flat.with(u, g))

# the state after the entry and the old element in the log
def Fw.U4(+u0: Nt.State, +q: Nat, +t: A.Sh, +b: Nat, +a: Nat, +i: Nat, +w0: List<&2, Nt.Wd>) -> Nt.State:
  Fw.Mv(w0, S3(u0, Nt.State.flat(u0), q, t, b, a, i), G3(Nt.State.flat(u0), q, t, b, a, i), 3n+q)

# and after the new element, and the newest version, in its block
def Fw.U7(+u0: Nt.State, +q: Nat, +t: A.Sh, +b: Nat, +a: Nat, +i: Nat, +w0: List<&2, Nt.Wd>, +c: Nat, +r: Nat, +row: List<&2, Nt.Wd>) -> Nt.State:
  +u5 = Mark(Fw.U4(u0, q, t, b, a, i, w0), 2n+c, Nat.add(3n+r, q))
  Mark(Fw.Mv(row, u5, Nt.State.flat(u5), Ag.Place(r, i, b)), b, q)

# the code of the entry, for an element of r fields: the array w gets the version q
def fw.entry.does(+r: Nat, +q1: Nat, +w: Nt.Wd, +l0: List<&2, Nt.Wd>, +i: Nat, +a: Nat, +t: A.Sh, +b: Nat, +k: Nat, +c: Nat, +q: Nat, +row: List<&2, Nt.Wd>, +w0: List<&2, Nt.Wd>, +s: Nt.State, +u0: Nt.State, +fs: List<&2, Nt.Fun>,
  +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(u0))), +hl: {List.length(&2, Nt.Wd, Con{w, l0}) == 9n+r : Nat},
  +g1: {Nt.Wds.get(Con{w, l0}, 1n) == Some{Nt.Wd.num{i}} : Maybe<&2, Nt.Wd>}, +g3: {Nt.Wds.get(Con{w, l0}, 3n) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}, +g4: {Nt.Wds.get(Con{w, l0}, 4n) == Some{A.Sh.wd(t, b)} : Maybe<&2, Nt.Wd>},
  +hw: Fw.Locs(Con{w, l0}, 7n, row), +lr: {List.length(&2, Nt.Wd, row) == r : Nat}, +l0w: {List.length(&2, Nt.Wd, w0) == r : Nat},
  +rl: {Alo.Log.run(q1, 3n+r, s, fs) == Nt.Res.ret{Nt.Wd.adr{c}, u0} : Nt.Res}, +i2: A.Is(Nt.Flat.ws(Nt.State.flat(u0)), 2n+c, Nt.Wd.num{q}),
  +hc: Sp.Le(3n+c, A.Flat.end(Nt.State.flat(u0))), +hq: Sp.Le(Nat.add(3n+r, q), A.Flat.end(Nt.State.flat(u0))), +hb: Sp.Le(3n+b, A.Flat.end(Nt.State.flat(u0))), +hx: Sp.Le(Nat.add(r, Ag.Place(r, i, b)), A.Flat.end(Nt.State.flat(u0))),
  +far: Sp.Alt(Sp.Le(Nat.add(r, Ag.Place(r, i, b)), 3n+q), Sp.Le(Nat.add(r, 3n+q), Ag.Place(r, i, b))), +in: A.Row.in(w0, Nt.Flat.ws(G3(Nt.State.flat(u0), q, t, b, a, i)), Ag.Place(r, i, b)),
  +fa: {Nt.Nat.fits(a) == True{} : Bool}, +deep: Sp.Le(k, Nt.Flat.depth()), cw: Counts(w, Nt.Flat.size(k))) ->
  D.Does(Rt.Set.log(r, Set.b(), 9n+r, Rt.Ret(Nt.Wd.none{})), q1, Con{w, l0}, s, fs, Nt.Res.ret{Nt.Wd.arr{q, 0n, k, True{}}, Fw.U7(u0, q, t, b, a, i, w0, c, r, row)}):
  +ls = {Con{w, l0} : List<&2, Nt.Wd>}
  +f0 = Nt.State.flat(u0)
  +end = A.Flat.end(f0)
  +x = Ag.Place(r, i, b)
  +z = Nat.add(3n+r, q)
  +wd = A.Sh.wd(t, b)
  +ac = {Nt.Wd.adr{c} : Nt.Wd}
  +nq = {Nt.Wd.num{q} : Nt.Wd}
  +ax = {Nt.Wd.adr{x} : Nt.Wd}
  +aq = {Nt.Wd.adr{q} : Nt.Wd}
  +l1 = Nt.Wds.snoc(ls, ac)
  +l2 = Nt.Wds.snoc(l1, nq)
  +l3 = Nt.Wds.snoc(l2, ax)
  +l4 = Nt.Wds.snoc(l3, aq)
  +l5 = Fw.App(l4, w0)
  +g1v = G1(f0, q, t, b)
  +g2v = G2(f0, q, t, b, a)
  +g3v = G3(f0, q, t, b, a, i)
  +s1 = Ao.With(u0, g1v)
  +s2 = Ao.With(s1, g2v)
  +s3 = S3(u0, f0, q, t, b, a, i)
  +u4 = Fw.U4(u0, q, t, b, a, i, w0)
  +f4 = Nt.State.flat(u4)
  +u5 = Mark(u4, 2n+c, z)
  +f5 = Nt.State.flat(u5)
  +u6 = Fw.Mv(row, u5, f5, x)
  +f6 = Nt.State.flat(u6)
  +u7 = Fw.U7(u0, q, t, b, a, i, w0, c, r, row)
  +hl1 = fw.len.new(ls, ac, 9n+r, hl)
  +hl2 = fw.len.new(l1, nq, 10n+r, hl1)
  +hl3 = fw.len.new(l2, ax, 11n+r, hl2)
  +hl4 = fw.len.new(l3, aq, 12n+r, hl3)
  +gc1 = fw.get.new(ls, ac, 9n+r, hl)
  +gc2 = fw.get.snoc(l1, nq, 9n+r, ac, gc1)
  +gc4 = fw.get.snoc(l3, aq, 9n+r, ac, fw.get.snoc(l2, ax, 9n+r, ac, gc2))
  +gq2 = fw.get.new(l1, nq, 10n+r, hl1)
  +gq3 = fw.get.snoc(l2, ax, 10n+r, nq, gq2)
  +gq4 = fw.get.snoc(l3, aq, 10n+r, nq, gq3)
  +gx3 = fw.get.new(l2, ax, 11n+r, hl2)
  +gx4 = fw.get.snoc(l3, aq, 11n+r, ax, gx3)
  +ga4 = fw.get.new(l3, aq, 12n+r, hl3)
  +h1b = fw.get.snoc(l1, nq, 1n, Nt.Wd.num{i}, fw.get.snoc(ls, ac, 1n, Nt.Wd.num{i}, g1))
  +h4b = fw.get.snoc(l1, nq, 4n, wd, fw.get.snoc(ls, ac, 4n, wd, g4))
  +h14 = fw.get.four(ls, ac, nq, ax, aq, 1n, Nt.Wd.num{i}, g1)
  +h34 = fw.get.four(ls, ac, nq, ax, aq, 3n, Nt.Wd.adr{a}, g3)
  +h44 = fw.get.four(ls, ac, nq, ax, aq, 4n, wd, g4)
  +gc5 = fw.get.app(l4, w0, 9n+r, ac, gc4)
  +gq5 = fw.get.app(l4, w0, 10n+r, nq, gq4)
  +gx5 = fw.get.app(l4, w0, 11n+r, ax, gx4)
  +ga5 = fw.get.app(l4, w0, 12n+r, aq, ga4)
  +h45 = fw.get.app(l4, w0, 4n, wd, h44)
  +hw5 = fw.locs.app(row, l4, w0, 7n, fw.locs.snoc(row, l3, aq, 7n, fw.locs.snoc(row, l2, ax, 7n, fw.locs.snoc(row, l1, nq, 7n, fw.locs.snoc(row, ls, ac, 7n, hw)))))
  +eg1 = {Aw.wrote.end(f0, q, wd) : {end == A.Flat.end(g1v) : Nat}}
  +eg2 = {Equal.trans(Nat, end, A.Flat.end(g1v), A.Flat.end(g2v), eg1, Aw.wrote.end(g1v, 1n+q, Nt.Wd.num{a})) : {end == A.Flat.end(g2v) : Nat}}
  +eg3 = {Equal.trans(Nat, end, A.Flat.end(g2v), A.Flat.end(g3v), eg2, Aw.wrote.end(g2v, 2n+q, Nt.Wd.num{i})) : {end == A.Flat.end(g3v) : Nat}}
  +h4 = {fw.mv.has(w0, s3, g3v, 3n+q, Ao.flat.with(s2, g3v)) : Aw.Has(g3v, Au.Row.puts(w0, 3n+q), f4)}
  +eg4 = {Equal.trans(Nat, end, A.Flat.end(g3v), A.Flat.end(f4), eg3, Equal.sym(Nat, A.Flat.end(f4), A.Flat.end(g3v), Aw.has.end(g3v, f4, Au.Row.puts(w0, 3n+q), h4))) : {end == A.Flat.end(f4) : Nat}}
  +eg5 = {Equal.trans(Nat, end, A.Flat.end(f4), A.Flat.end(f5), eg4, Equal.trans(Nat, A.Flat.end(f4), A.Flat.end(Ao.Wrote(f4, 2n+c, Nt.Wd.num{z})), A.Flat.end(f5), Aw.wrote.end(f4, 2n+c, Nt.Wd.num{z}),
    Equal.sym(Nat, A.Flat.end(f5), A.Flat.end(Ao.Wrote(f4, 2n+c, Nt.Wd.num{z})), fw.with.end(u4, Ao.Wrote(f4, 2n+c, Nt.Wd.num{z}))))) : {end == A.Flat.end(f5) : Nat}}
  +h6 = {fw.mv.has(row, u5, f5, x, {==}) : Aw.Has(f5, Au.Row.puts(row, x), f6)}
  +eg6 = {Equal.trans(Nat, end, A.Flat.end(f5), A.Flat.end(f6), eg5, Equal.sym(Nat, A.Flat.end(f6), A.Flat.end(f5), Aw.has.end(f5, f6, Au.Row.puts(row, x), h6))) : {end == A.Flat.end(f6) : Nat}}
  +q3 = {L.lin([r, q, end], L.P{L.C{3n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (hq, Unit{}), {==}) : Sp.Le(3n+q, end)}
  +q1e = {L.lin([q, end], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (q3, Unit{}), {==}) : Sp.Le(1n+q, end)}
  +q2e = {L.lin([q, end], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (q3, Unit{}), {==}) : Sp.Le(2n+q, end)}
  +f2c = {Ft.below(2n+c, end, cap, L.lin([c, end], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (hc, Unit{}), {==})) : {Nt.Nat.fits(2n+c) == True{} : Bool}}
  +fb = {Ft.below(b, end, cap, L.lin([b, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (hb, Unit{}), {==})) : {Nt.Nat.fits(b) == True{} : Bool}}
  +fq = {Ft.below(q, end, cap, K.le.trans(q, 1n+q, end, L.le.up(1n, q), q1e)) : {Nt.Nat.fits(q) == True{} : Bool}}
  +f1q = {Ft.below(1n+q, end, cap, K.le.trans(1n+q, 2n+q, end, L.le.up(1n, 1n+q), q2e)) : {Nt.Nat.fits(1n+q) == True{} : Bool}}
  +f2q = {Ft.below(2n+q, end, cap, K.le.trans(2n+q, 3n+q, end, L.le.up(1n, 2n+q), q3)) : {Nt.Nat.fits(2n+q) == True{} : Bool}}
  +fz = {Ft.below(z, end, cap, hq) : {Nt.Nat.fits(z) == True{} : Bool}}
  +inx = {L.lin([r, x, end], L.V{1n}, L.V{2n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}], (hx, Unit{}), {==}) : Sp.Le(x, end)}
  +hi3 = {(%fw.add.three(r, q) : Sp.Le(_, end); hq) : Sp.Le(Nat.add(r, 3n+q), end)}
  +sum0 = {Equal.trans(Nat, Nat.add(List.length(&2, Nt.Wd, w0), 0n), List.length(&2, Nt.Wd, w0), r, K.add.zero(List.length(&2, Nt.Wd, w0)), l0w) : {Nat.add(List.length(&2, Nt.Wd, w0), 0n) == r : Nat}}
  +sumr = {Equal.trans(Nat, Nat.add(List.length(&2, Nt.Wd, row), 0n), List.length(&2, Nt.Wd, row), r, K.add.zero(List.length(&2, Nt.Wd, row)), lr) : {Nat.add(List.length(&2, Nt.Wd, row), 0n) == r : Nat}}
  +b1e = {L.lin([b, end], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (hb, Unit{}), {==}) : Sp.Le(1n+b, end)}
  +dret = {(Nt.Wd.arr{q, 0n, k, True{}}, (fw.ret.exp(u7, w, Fw.App(Nt.Wds.snoc(Nt.Wds.snoc(Nt.Wds.snoc(Nt.Wds.snoc(l0, ac), nq), ax), aq), w0), 11n+r, q, k, deep, Ft.eight(q, end, cap, q1e), ga5, cw), {==})) :
    D.Does(Nt.Ins.ret{Nt.Exp.op{Nt.Op.arr{}, Rt.L(12n+r), Rt.Block.count(Rt.L(0n))}}, q1, l5, u7, fs, Nt.Res.ret{Nt.Wd.arr{q, 0n, k, True{}}, u7})}
  +o = {Nt.Res.ret{Nt.Wd.arr{q, 0n, k, True{}}, u7} : Nt.Res}
  +c3 = {Rt.Put(Set.b(), Rt.L(10n+r), Nt.Ins.ret{Nt.Exp.op{Nt.Op.arr{}, Rt.L(12n+r), Rt.Block.count(Rt.L(0n))}}) : Nt.Ins}
  +dc3 = {(nq, (u7, (loc.exp(u6, 10n+r, l5, nq, gq5), (Ao.store(u6, f6, Nt.State.exp(u6, Set.b(), l5), b, nq, {==}, fw.b.exp(u6, l5, t, b, h45, fb), (%eg6 : Sp.Le(1n+b, _); b1e)), dret)))) : D.Does(c3, q1, l5, u6, fs, o)}
  +c2 = {Rt.Set.put(r, 0n, Rt.L(11n+r), c3) : Nt.Ins}
  +dput = {fw.put.does(r, row, 0n, 11n+r, x, r, l5, u5, f5, fs, c3, q1, o, {==}, (%eg5 : Ft.Cap(Sp.Pages.most(), _); cap), lr, sumr, (%eg5 : Sp.Le(Nat.add(r, x), _); hx), gx5, hw5, dc3) : D.Does(c2, q1, l5, u5, fs, o)}
  +c1 = {Rt.Put(Rt.Plus(Rt.L(9n+r), Rt.N(2n)), Rt.Add(Rt.L(10n+r), Rt.N(3n+r)), c2) : Nt.Ins}
  +dc1 = {(Nt.Wd.num{z}, (u5, (add.loc(u4, 10n+r, q, 3n+r, l5, gq5, fz), (Ao.store(u4, f4, Nt.State.exp(u4, Rt.Plus(Rt.L(9n+r), Rt.N(2n)), l5), 2n+c, Nt.Wd.num{z}, {==}, plus.loc(u4, 9n+r, c, 2n, l5, gc5, f2c), (%eg4 : Sp.Le(3n+c, _); hc)), dput)))) :
    D.Does(c1, q1, l5, u4, fs, o)}
  +dmove = {fw.move.does(r, w0, 0n, 13n+r, 11n+r, 12n+r, x, q, r, l4, s3, g3v, fs, c1, q1, o, Ao.flat.with(s2, g3v), (%eg3 : Ft.Cap(Sp.Pages.most(), _); cap), l0w, sum0, far,
    (%eg3 : Sp.Le(Nat.add(r, x), _); hx), (%eg3 : Sp.Le(Nat.add(r, 3n+q), _); hi3), in, gx4, ga4, hl4, dc1) : D.Does(Rt.Set.move(r, 0n, 13n+r, Rt.L(11n+r), Rt.L(12n+r), c1), q1, l4, s3, fs, o)}
  +dput3 = {(Nt.Wd.num{i}, (s3, (loc.exp(s2, 1n, l4, Nt.Wd.num{i}, h14), (Ao.store(s2, g2v, Nt.State.exp(s2, Rt.Plus(Rt.L(12n+r), Rt.N(2n)), l4), 2n+q, Nt.Wd.num{i}, Ao.flat.with(s1, g2v), plus.loc(s2, 12n+r, q, 2n, l4, ga4, f2q), (%eg2 : Sp.Le(3n+q, _); q3)), dmove)))) :
    D.Does(Rt.Put(Rt.Plus(Rt.L(12n+r), Rt.N(2n)), Rt.L(1n), Rt.Set.move(r, 0n, 13n+r, Rt.L(11n+r), Rt.L(12n+r), c1)), q1, l4, s2, fs, o)}
  +dput2 = {(Nt.Wd.num{a}, (s2, (num.loc(s1, 3n, a, l4, h34, fa), (Ao.store(s1, g1v, Nt.State.exp(s1, Rt.Plus(Rt.L(12n+r), Rt.N(1n)), l4), 1n+q, Nt.Wd.num{a}, Ao.flat.with(u0, g1v), plus.loc(s1, 12n+r, q, 1n, l4, ga4, f1q), (%eg1 : Sp.Le(2n+q, _); q2e)), dput3)))) :
    D.Does(Rt.Put(Rt.Plus(Rt.L(12n+r), Rt.N(1n)), Rt.Num(Rt.L(3n)), Rt.Put(Rt.Plus(Rt.L(12n+r), Rt.N(2n)), Rt.L(1n), Rt.Set.move(r, 0n, 13n+r, Rt.L(11n+r), Rt.L(12n+r), c1))), q1, l4, s1, fs, o)}
  +dput1 = {(wd, (s1, (loc.exp(u0, 4n, l4, wd, h44), (Ao.store(u0, f0, Nt.State.exp(u0, Rt.L(12n+r), l4), q, wd, {==}, loc.exp(u0, 12n+r, l4, aq, ga4), q1e), dput2)))) :
    D.Does(Rt.Put(Rt.L(12n+r), Rt.L(4n), Rt.Put(Rt.Plus(Rt.L(12n+r), Rt.N(1n)), Rt.Num(Rt.L(3n)), Rt.Put(Rt.Plus(Rt.L(12n+r), Rt.N(2n)), Rt.L(1n), Rt.Set.move(r, 0n, 13n+r, Rt.L(11n+r), Rt.L(12n+r), c1)))), q1, l4, u0, fs, o)}
  +dentry = {(ax, (fw.el.exp(u0, l2, t, b, r, i, h4b, h1b, end, cap, inx, fb), (aq, (adr.loc(u0, 10n+r, q, l3, gq3, fq), dput1)))) : D.Does(Rt.Set.entry(r, Set.b(), Rt.L(9n+r), 10n+r), q1, l2, u0, fs, o)}
  ([Nt.Wd.num{3n+r}], (ac, (u0, (exps.cons(s, Rt.N(3n+r), Nil{}, ls, Nt.Wd.num{3n+r}, Nil{}, Ar.imm(s, Nt.Wd.num{3n+r}, ls), nil.exp(s, ls)), (rl, Inr{(Ar.none.test(u0, 9n+r, ac, False{}, l1, gc1, {==}),
    (nq, (Ao.fetch(u0, f0, Nt.State.exp(u0, Rt.Plus(Rt.L(9n+r), Rt.N(2n)), l1), 2n+c, nq, {==}, plus.loc(u0, 9n+r, c, 2n, l1, gc1, f2c), hc, i2), dentry)))})))))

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
      +n = {fw.len.snoc(p, y) : {List.length(&2, Nt.Wd, Nt.Wds.snoc(p, y)) == 1n+List.length(&2, Nt.Wd, p) : Nat}}
      (fw.get.mid(p, y, rest), (%fw.app.snoc(p, y, rest) : Fw.Locs(_, 1n+List.length(&2, Nt.Wd, p), rest); %n : Fw.Locs(Fw.App(Nt.Wds.snoc(p, y), rest), _, rest); fw.locs.self(rest, Nt.Wds.snoc(p, y))))

# the code of the log for an element of r fields
def Fw.Log(+r: Nat) -> Nt.Ins:
  Rt.Set.log(r, Set.b(), 9n+r, Rt.Ret(Nt.Wd.none{}))

# the locals before it: the fields, then the newest version and the size of the block
def Fw.L8(+w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +row: List<&2, Nt.Wd>, +n: Nat) -> List<&2, Nt.Wd>:
  Ls(w, i, v, a, t, b, tw, Nt.Wds.snoc(Nt.Wds.snoc(row, Nt.Wd.num{a}), Nt.Wd.num{n}))

def fw.l8.len(+w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +row: List<&2, Nt.Wd>, +n: Nat, +r: Nat, +lr: {List.length(&2, Nt.Wd, row) == r : Nat}) -> {List.length(&2, Nt.Wd, Fw.L8(w, i, v, a, t, b, tw, row, n)) == 9n+r : Nat}:
  +x = Nt.Wds.snoc(row, Nt.Wd.num{a})
  +e = {Equal.trans(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(x, Nt.Wd.num{n})), 1n+List.length(&2, Nt.Wd, x), 2n+r, fw.len.snoc(x, Nt.Wd.num{n}), Equal.cong(Nat, Nat, m => 1n+m, List.length(&2, Nt.Wd, x), 1n+r, fw.len.new(row, Nt.Wd.num{a}, r, lr))) :
    {List.length(&2, Nt.Wd, Nt.Wds.snoc(x, Nt.Wd.num{n})) == 2n+r : Nat}}
  Equal.cong(Nat, Nat, m => 7n+m, List.length(&2, Nt.Wd, Nt.Wds.snoc(x, Nt.Wd.num{n})), 2n+r, e)

def fw.l8.locs(+w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +row: List<&2, Nt.Wd>, +n: Nat) -> Fw.Locs(Fw.L8(w, i, v, a, t, b, tw, row, n), 7n, row):
  +p = Ls(w, i, v, a, t, b, tw, Nil{})
  fw.locs.snoc(row, Ls(w, i, v, a, t, b, tw, Nt.Wds.snoc(row, Nt.Wd.num{a})), Nt.Wd.num{n}, 7n, fw.locs.snoc(row, Ls(w, i, v, a, t, b, tw, row), Nt.Wd.num{a}, 7n, fw.locs.self(row, p)))

def fw.pushed.of(+c: Nt.Ins, +q1: Nat, +ls: List<&2, Nt.Wd>, +i: Nat, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +w0: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, +max: Nat, +q: Nat, +u: Nt.State, +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat},
  d: D.Does(c, q1, ls, s, fs, Nt.Res.ret{Nt.Wd.arr{q, 0n, k, True{}}, u}), mv: As.Moves(s, u), +stay: Ad.Stay(ds, xs), h: Av.Newest(xs, Nt.State.flat(u), max, b, Au.Pushed(t, k, es, us, q, i, w0, row))) -> T(c, q1, ls, s, fs, ds, max, k, Tree.push(t, k, i, es, row)):
  (+ys, (flat, (af, has))) = h
  Inr{(q, (u, (ys, (d, (mv, (flat, (Ad.after.trans(ds, xs, ys, Ad.stay.after(ds, xs, stay), af), arr.push(ys, b, t, k, es, us, q, w0, i, row, lt, len, has))))))))}

# the push from the code for an element of r fields
def fw.push.close(+q1: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +w0: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +u0: Nt.State, +xs: List<&2, A.Blk>, +m: Nat, +vs: List<&2, A.Ent>, +c: Nat,
  +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(u0))), +ends: Ends(c, A.Ents.end(vs, c), A.Sh.r(t), b, Ag.Place(A.Sh.r(t), i, b), A.Flat.end(Nt.State.flat(u0))), +i2: A.Is(Nt.Flat.ws(Nt.State.flat(u0)), 2n+c, Nt.Wd.num{A.Ents.end(vs, c)}), +cx: Chunked(Nt.State.flat(u0), xs, max, c, m, vs, A.Sh.r(t)), +bl: Block.at(xs, b, t, k, es, us, i, w0), +stay: Ad.Stay(ds, xs),
  +rv: A.Row.is(A.Sh.r(t), row), +l0: {List.length(&2, Nt.Wd, w0) == A.Sh.r(t) : Nat}, +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat}, +deep: Sp.Le(k, Nt.Flat.depth()), cw: Counts(w, Nt.Flat.size(k)), +fa: {Nt.Nat.fits(A.Olds.top(us, 2n+b)) == True{} : Bool}, +mv0: As.Moves(s, u0),
  +rl: {Alo.Log.run(q1, 3n+A.Sh.r(t), s, fs) == Nt.Res.ret{Nt.Wd.adr{c}, u0} : Nt.Res},
  +far: Sp.Alt(Sp.Le(Nat.add(A.Sh.r(t), Ag.Place(A.Sh.r(t), i, b)), 3n+A.Ents.end(vs, c)), Sp.Le(Nat.add(A.Sh.r(t), 3n+A.Ents.end(vs, c)), Ag.Place(A.Sh.r(t), i, b))),
  +in: A.Row.in(w0, Nt.Flat.ws(G3(Nt.State.flat(u0), A.Ents.end(vs, c), t, b, A.Olds.top(us, 2n+b), i)), Ag.Place(A.Sh.r(t), i, b))) ->
  T(Fw.Log(A.Sh.r(t)), q1, Fw.L8(w, i, v, A.Olds.top(us, 2n+b), t, b, tw, row, Nt.Flat.size(k)), s, fs, ds, max, k, Tree.push(t, k, i, es, row)):
  (+e1, (+e2, (+e3, e40))) = ends
  (_, (_, lt0)) = bl
  +lt = {lt0 : Sp.Le(1n+i, Nt.Flat.size(k))}
  +r = A.Sh.r(t)
  +x = Ag.Place(r, i, b)
  +q = A.Ents.end(vs, c)
  +z = Nat.add(3n+r, q)
  +a = A.Olds.top(us, 2n+b)
  +n = Nt.Flat.size(k)
  +f0 = Nt.State.flat(u0)
  +end = A.Flat.end(f0)
  +e = {A.Ent{t, b, a, i, w0} : A.Ent}
  +g1 = G1(f0, q, t, b)
  +g2 = G2(f0, q, t, b, a)
  +g3 = G3(f0, q, t, b, a, i)
  +s1 = Ao.With(u0, g1)
  +s2 = Ao.With(s1, g2)
  +s3 = S3(u0, f0, q, t, b, a, i)
  +u4 = Fw.U4(u0, q, t, b, a, i, w0)
  +u5 = Mark(u4, 2n+c, z)
  +u6 = Fw.Mv(row, u5, Nt.State.flat(u5), x)
  +u7 = Mark(u6, b, q)
  +e4 = {e40 : Sp.Le(Nat.add(r, x), end)}
  +lr = set.len(r, row, rv)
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
    fw.entry.does(r, q1, w, Con{Nt.Wd.num{i}, Con{v, Con{Nt.Wd.adr{a}, Con{A.Sh.wd(t, b), Con{Nt.Wd.num{r}, Con{tw, Nt.Wds.snoc(Nt.Wds.snoc(row, Nt.Wd.num{a}), Nt.Wd.num{n})}}}}}}, i, a, t, b, k, c, q, row, w0, s, u0, fs, cap,
      fw.l8.len(w, i, v, a, t, b, tw, row, n, r, lr), {==}, {==}, {==}, fw.l8.locs(w, i, v, a, t, b, tw, row, n), lr, l0, rl, i2, e1, e2, e3, e4, far, in, fa, deep, cw),
    As.moves.trans(s, u0, u7, mv0, As.moves.trans(u0, u4, u7, m4, As.moves.trans(u4, u5, u7, As.moves.with(u4, Ao.Wrote(g4, 2n+c, Nt.Wd.num{z})), As.moves.trans(u5, u6, u7, m6, As.moves.with(u6, Ao.Wrote(g6, b, Nt.Wd.num{q})))))), stay,
    mem.push(f0, g5, g7, xs, max, c, m, vs, b, t, k, es, us, i, w0, row, h5, h7, rv, l0, cx, bl))

def fw.push.some(+q1: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +w0: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +u0: Nt.State, +xs: List<&2, A.Blk>, +m: Nat, +vs: List<&2, A.Ent>, +c: Nat,
  +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(u0))), +cx: Chunked(Nt.State.flat(u0), xs, max, c, m, vs, A.Sh.r(t)), +bl: Block.at(xs, b, t, k, es, us, i, w0), +stay: Ad.Stay(ds, xs),
  +rv: A.Row.is(A.Sh.r(t), row), +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat}, +deep: Sp.Le(k, Nt.Flat.depth()), cw: Counts(w, Nt.Flat.size(k)), +fa: {Nt.Nat.fits(A.Olds.top(us, 2n+b)) == True{} : Bool}, +mv0: As.Moves(s, u0),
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
  +rv: A.Row.is(A.Sh.r(t), row), +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat}, +deep: Sp.Le(k, Nt.Flat.depth()), cw: Counts(w, Nt.Flat.size(k)), +fa: {Nt.Nat.fits(A.Olds.top(us, 2n+b)) == True{} : Bool}, +mv0: As.Moves(s, u0),
  +rl: {Alo.Log.run(q1, 3n+A.Sh.r(t), s, fs) == Nt.Res.ret{Nt.Wd.adr{c}, u0} : Nt.Res}) -> T(Fw.Log(A.Sh.r(t)), q1, Fw.L8(w, i, v, A.Olds.top(us, 2n+b), t, b, tw, row, Nt.Flat.size(k)), s, fs, ds, max, k, Tree.push(t, k, i, es, row)):
  (hb, more) = bl
  +bx = {(Ad.stay.has(ds, xs, b, A.Blk{t, k, es, us}, {==}, stay, hb), more) : Block.at(xs, b, t, k, es, us, i, w0)}
  fw.push.some(q1, w, i, v, row, t, b, tw, k, es, us, w0, s, fs, ds, max, u0, xs, m, vs, c, cap, cx, bx, stay, rv, len, deep, cw, fa, mv0, rl, words.of(Nt.State.flat(u0), xs, max, c, m, vs, t, k, es, us, b, i, w0, cx, bx))

def fw.push.got(+q1: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +w0: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +bl: Block.at(ds, b, t, k, es, us, i, w0),
  +rv: A.Row.is(A.Sh.r(t), row), +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat}, +deep: Sp.Le(k, Nt.Flat.depth()), cw: Counts(w, Nt.Flat.size(k)), +fa: {Nt.Nat.fits(A.Olds.top(us, 2n+b)) == True{} : Bool}, +f3: {Nt.Nat.fits(3n+A.Sh.r(t)) == True{} : Bool},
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
  +hi = {hi0 : Sp.Le(Nat.add(A.Block.size(A.Sh.r(t), Nt.Flat.size(j)), b), A.Flat.end(f))}
  +x = {A.Blk{t, j, es, us} : A.Blk}
  +mm = {Ag.reads.memory(ds, f, rd) : Al.Memory(ds, f)}
  +in = {Al.memory.in(ds, f, mm) : A.Dir.in(ds, Nt.Flat.ws(f))}
  (has, (at, (dj, (len, (top, (size, (L.lin([Nat.mul(Nt.Flat.size(j), A.Sh.r(t)), b, A.Flat.end(f)], L.P{L.C{3n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (hi, Unit{}), {==}),
    Ag.top.fits(ds, f, A.Olds.top(us, 2n+b), A.Sh.wd(t, b), mm, Ag.blk.word(x, ds, Nt.Flat.ws(f), in, A.Olds.top(us, 2n+b), t, b, es, Ag.reads.linked(ds, f, b, x, rd, has), has, Al.dir.block(ds, Nt.Flat.ws(f), b, x, in, has), {==}, Ag.at.top(us, es, 2n+b))))))))))

def t.test(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +uw: Bool, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>,
  +h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1), +bl: Block.of(f, ds, t, b, j, es, us, a, ea)) -> T(Set.test(), q1, Ls(Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, Nil{}), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row})):
  (_, (+hm, (+hf, (_, (+flat, (+good, _)))))) = h
  (_, (_, (_, (_, (+top, (_, (+hi, _))))))) = bl
  +u = A.Olds.top(us, 2n+b)
  +end = A.Flat.end(f)
  +c = As.flat.cap(f, ds, max, hm, flat)
  +dk = Ac.good.deep(t, k, i, s0, ea, Some{row}, good)
  +w = {Nt.Wd.arr{a, s0, k, uw} : Nt.Wd}
  +l6 = Ls(w, i, v, a, t, b, tw, Nil{})
  t.map(Set.newest(), Set.test(), q1, Ls(w, i, v, a, t, b, tw, [Nt.Wd.num{u}]), l6, s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row}),
    t.newest(q1, f, ds, max, a, s0, k, uw, i, v, row, t, b, y, ea, tw, s, fs, j, es, us, h, count.w(s, a, s0, k, uw, dk), bl, dk, c, Ae.known(Nat.is_eq(u, a))),
    +o => d => (Nt.Wd.num{u}, (Ao.fetch(s, f, Nt.State.exp(s, Set.b(), l6), b, Nt.Wd.num{u}, hf, b.exp(s, w, i, v, a, t, b, tw, Nil{}, Ft.below(b, end, c, L.lin([b, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (hi, Unit{}), {==}))), L.lin([b, end], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (hi, Unit{}), {==}), top), d)))

def facts.mem(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +s: Nt.State, +fs: List<&2, Nt.Fun>, h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1)) -> A.Flat.is(f, ds, max):
  (_, (_, (_, (_, (a1, _))))) = h
  a1

def facts.cap(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +s: Nt.State, +fs: List<&2, Nt.Fun>, h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1)) -> Ft.Cap(Sp.Pages.most(), A.Flat.end(f)):
  (_, (hm, (_, (_, (flat, _))))) = h
  As.flat.cap(f, ds, max, hm, flat)

def facts.from(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +s: Nt.State, +fs: List<&2, Nt.Fun>, h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1)) -> Af.Source(ds, t, b, y, a, ea):
  (_, (_, (_, (_, (_, (_, (a1, _))))))) = h
  a1

def t.block(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +uw: Bool, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1), +from: Af.Source(ds, t, b, y, a, ea)) -> T(Set.test(), q1, Ls(Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, Nil{}), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row})):
  match y from:
    case A.Blk{+u, +j, +es, +us} Tuple{+has, Tuple{+e0, +at}}:
      +e = {e0 : {u == t : A.Sh}}
      +x = {A.Blk{u, j, es, us} : A.Blk}
      +g = {(%Equal.sym(A.Sh, u, t, e) : Facts(f, ds, max, a, s0, k, i, v, row, _, b, x, ea, s, fs, q1); h) : Facts(f, ds, max, a, s0, k, i, v, row, u, b, x, ea, s, fs, q1)}
      +flat = {facts.mem(q1, f, ds, max, a, s0, k, i, v, row, t, b, x, ea, s, fs, h) : A.Flat.is(f, ds, max)}
      %e : T(Set.test(), q1, Ls(Nt.Wd.arr{a, s0, k, uw}, i, v, a, _, b, tw, Nil{}), s, fs, ds, max, k, Ac.Copy.tree(_, k, i, s0, ea, Some{row}))
      t.test(q1, f, ds, max, a, s0, k, uw, i, v, row, u, b, x, ea, tw, s, fs, j, es, us, g, block.of(f, ds, u, b, j, es, us, a, ea, has, at, Ag.flat.reads(ds, f, max, facts.cap(q1, f, ds, max, a, s0, k, i, v, row, t, b, x, ea, s, fs, h), flat), Ag.dir.is(ds, f, max, b, x, flat, has)))
    case A.Gap{_} Tuple{_, Tuple{_, at}}:
      K.none.some(List<&2, A.Row()>, T(Set.test(), q1, Ls(Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, Nil{}), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row})), ea, at)
    case A.Log{_, _} Tuple{_, Tuple{_, at}}:
      K.none.some(List<&2, A.Row()>, T(Set.test(), q1, Ls(Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, Nil{}), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row})), ea, at)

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
  Ls(w, i, v, a, t, b, tw, Nt.Wds.snoc(row, Nt.Wd.num{m}))

def Fw.Ls2(+w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +row: List<&2, Nt.Wd>, +m: Nat, +n: Nat) -> List<&2, Nt.Wd>:
  Ls(w, i, v, a, t, b, tw, Nt.Wds.snoc(Nt.Wds.snoc(row, Nt.Wd.num{m}), Nt.Wd.num{n}))

def fw.newest.test(+u: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +row: List<&2, Nt.Wd>, +m: Nat, +r: Nat, +lr: {List.length(&2, Nt.Wd, row) == r : Nat}, +fits: {Nt.Nat.fits(m) == True{} : Bool}) ->
  {Nt.State.test(u, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(7n+r)), Rt.L(3n), Fw.Ls1(w, i, v, a, t, b, tw, row, m)) == Some{Nat.is_eq(m, a)} : Maybe<&2, Bool>}:
  +l = Fw.Ls1(w, i, v, a, t, b, tw, row, m)
  Ao.test.at(Nt.Test.eq{}, Nt.State.exp(u, Rt.Adr(0n, Rt.L(7n+r)), l), Nt.State.exp(u, Rt.L(3n), l), Nt.Wd.adr{m}, Nt.Wd.adr{a}, Some{Nat.is_eq(m, a)},
    adr.loc(u, 7n+r, m, l, fw.get.new(row, Nt.Wd.num{m}, r, lr), fits), loc.exp(u, 3n, l, Nt.Wd.adr{a}, {==}), {==})

def fw.whole.test(s: Nt.State, +u: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +row: List<&2, Nt.Wd>, +m: Nat, +n: Nat, +z: Nat, +r: Nat, +lr: {List.length(&2, Nt.Wd, row) == r : Nat}, h: Cw(s, w, z)) ->
  {Nt.State.test(u, Nt.Test.eq{}, Rt.Block.count(Rt.L(0n)), Rt.L(8n+r), Fw.Ls2(w, i, v, a, t, b, tw, row, m, n)) == Some{Nat.is_eq(z, n)} : Maybe<&2, Bool>}:
  +l = Fw.Ls2(w, i, v, a, t, b, tw, row, m, n)
  +x = Nt.Wds.snoc(row, Nt.Wd.num{m})
  +l0 = {Con{Nt.Wd.num{i}, Con{v, Con{Nt.Wd.adr{a}, Con{A.Sh.wd(t, b), Con{Nt.Wd.num{A.Sh.r(t)}, Con{tw, Nt.Wds.snoc(x, Nt.Wd.num{n})}}}}}} : List<&2, Nt.Wd>}
  Ao.test.at(Nt.Test.eq{}, Nt.State.exp(u, Rt.Block.count(Rt.L(0n)), l), Nt.State.exp(u, Rt.L(8n+r), l), Nt.Wd.num{z}, Nt.Wd.num{n}, Some{Nat.is_eq(z, n)},
    cw.of(s, u, w, z, l0, h), loc.exp(u, 8n+r, l, Nt.Wd.num{n}, fw.get.new(x, Nt.Wd.num{n}, 1n+r, fw.len.new(row, Nt.Wd.num{m}, r, lr))), {==})

# the push when the array is the whole block
def fw.t.top(+q1: Nat, +w: Nt.Wd, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +found: Set.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max),
  +steps: Sp.Le(Ac.Steps(max), q1), +cw: Cw(s, w, Nt.Flat.size(k)), +rv: A.Row.is(A.Sh.r(t), row), +rs: Sp.Le(A.Sh.r(t), 8n), +has: A.Dir.has(ds, b, A.Blk{t, k, es, us}), +deep: Sp.Le(k, Nt.Flat.depth()), +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat}, +ft: {Nt.Nat.fits(A.Olds.top(us, 2n+b)) == True{} : Bool}, +lt: Sp.Le(1n+i, Nt.Flat.size(k)), g: Hp.Ex(A.Row(), x => {A.Els.get(es, i) == Some{x} : Maybe<&2, A.Row()>})) ->
  T(Fw.Log(A.Sh.r(t)), q1, Fw.L8(w, i, v, A.Olds.top(us, 2n+b), t, b, tw, row, Nt.Flat.size(k)), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, 0n, es, Some{row})):
  (+w0, get0) = g
  +get = {get0 : {A.Els.get(es, i) == Some{w0} : Maybe<&2, A.Row()>}}
  +r = A.Sh.r(t)
  fw.push.got(q1, w, i, v, row, t, b, tw, k, es, us, w0, s, fs, ds, max, hm, (has, (get, lt)), rv, len, deep, +u => +ls => cw.of(s, u, w, Nt.Flat.size(k), ls, cw), ft, Ft.fits.le(3n+r, 11, rs),
    log.at(q1, r, ds, max, s, f, fs, found, hm, hf, hx, flat, rs, steps))

# the push when the version is the newest one of its block and the array is the whole block
def fw.t.push(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +uw: Bool, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>,
  +h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1), +cw: Cw(s, Nt.Wd.arr{a, s0, k, uw}, Nt.Flat.size(k)), +bl: Block.of(f, ds, t, b, j, es, us, a, ea), +ev: {A.Olds.top(us, 2n+b) == a : Nat}, +ek: {j == k : Nat}) ->
  T(Fw.Log(A.Sh.r(t)), q1, Fw.Ls2(Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, row, A.Olds.top(us, 2n+b), Nt.Flat.size(j)), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row})):
  (+found, (+hm, (+hf, (+hx, (+flat, (+good, (_, (+steps, _)))))))) = h
  (+has, (+at, (+dj, (+len, (_, (_, (_, ft0))))))) = bl
  +ft = {ft0 : {Nt.Nat.fits(A.Olds.top(us, 2n+b)) == True{} : Bool}}
  +w = {Nt.Wd.arr{a, s0, k, uw} : Nt.Wd}
  +n = Nt.Flat.size(j)
  +p = {2n+b : Nat}
  +ro = {facts.row(t, k, i, s0, ea, row, good) : Sp.And(Sp.Le(1n+i, Nt.Flat.size(k)), A.Row.is(A.Sh.r(t), row))}
  +ee = {vers.top(us, es, p, a, ea, ev, at) : {es == ea : List<&2, A.Row()>}}
  +kj = {Equal.sym(Nat, j, k, ek) : {k == j : Nat}}
  +lt = {(%kj : Sp.Le(1n+i, Nt.Flat.size(_)); L.fst(Sp.Le(1n+i, Nt.Flat.size(k)), A.Row.is(A.Sh.r(t), row), ro)) : Sp.Le(1n+i, n)}
  +le = {(%kj : Sp.Le(Nat.add(Nt.Flat.size(_), s0), A.Els.len(ea)); Ac.good.le(t, k, i, s0, ea, Some{row}, good)) : Sp.Le(Nat.add(n, s0), A.Els.len(ea))}
  +e0 = {zero.of(n, s0, (%len : Sp.Le(Nat.add(n, s0), _); %Equal.sym(List<&2, A.Row()>, es, ea, ee) : Sp.Le(Nat.add(n, s0), A.Els.len(_)); le)) : {0n == s0 : Nat}}
  +cj = {(%kj : Cw(s, w, Nt.Flat.size(_)); cw) : Cw(s, w, n)}
  +rs = {L.snd(Sp.Le(1n, A.Sh.r(t)), Sp.Le(A.Sh.r(t), 8n), Ad2.sh.most(t, Ac.good.sh(t, k, i, s0, ea, Some{row}, good))) : Sp.Le(A.Sh.r(t), 8n)}
  %ek : T(Fw.Log(A.Sh.r(t)), q1, Fw.Ls2(w, i, v, a, t, b, tw, row, A.Olds.top(us, 2n+b), Nt.Flat.size(j)), s, fs, ds, max, _, Ac.Copy.tree(t, _, i, s0, ea, Some{row}))
  %e0 : T(Fw.Log(A.Sh.r(t)), q1, Fw.Ls2(w, i, v, a, t, b, tw, row, A.Olds.top(us, 2n+b), Nt.Flat.size(j)), s, fs, ds, max, j, Ac.Copy.tree(t, j, i, _, ea, Some{row}))
  %ee : T(Fw.Log(A.Sh.r(t)), q1, Fw.Ls2(w, i, v, a, t, b, tw, row, A.Olds.top(us, 2n+b), Nt.Flat.size(j)), s, fs, ds, max, j, Ac.Copy.tree(t, j, i, 0n, _, Some{row}))
  %ev : T(Fw.Log(A.Sh.r(t)), q1, Fw.Ls2(w, i, v, _, t, b, tw, row, A.Olds.top(us, 2n+b), Nt.Flat.size(j)), s, fs, ds, max, j, Ac.Copy.tree(t, j, i, 0n, es, Some{row}))
  fw.t.top(q1, w, f, ds, max, i, v, row, t, b, tw, s, fs, j, es, us, found, hm, hf, hx, flat, steps, cj, L.snd(Sp.Le(1n+i, Nt.Flat.size(k)), A.Row.is(A.Sh.r(t), row), ro), rs, has, dj, len, ft, lt, Ae.get.some(es, i, (%Equal.sym(Nat, A.Els.len(es), n, len) : Sp.Le(1n+i, _); lt)))

def fw.t.whole(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +uw: Bool, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>,
  +h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1), +cw: Cw(s, Nt.Wd.arr{a, s0, k, uw}, Nt.Flat.size(k)), +bl: Block.of(f, ds, t, b, j, es, us, a, ea), +ev: {A.Olds.top(us, 2n+b) == a : Nat}, +dk: Sp.Le(k, Nt.Flat.depth()), +dj: Sp.Le(j, Nt.Flat.depth()),
  +lr: {List.length(&2, Nt.Wd, row) == A.Sh.r(t) : Nat}, d: Ae.Known(Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j)))) ->
  T(Fw.Whole(A.Sh.r(t)), q1, Fw.Ls2(Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, row, A.Olds.top(us, 2n+b), Nt.Flat.size(j)), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row})):
  match d:
    case Inl{+c1}:
      +r = A.Sh.r(t)
      +w = {Nt.Wd.arr{a, s0, k, uw} : Nt.Wd}
      +l = Fw.Ls2(w, i, v, a, t, b, tw, row, A.Olds.top(us, 2n+b), Nt.Flat.size(j))
      +wt = {fw.whole.test(s, s, w, i, v, a, t, b, tw, row, A.Olds.top(us, 2n+b), Nt.Flat.size(j), Nt.Flat.size(k), r, lr, cw) : {Nt.State.test(s, Nt.Test.eq{}, Rt.Block.count(Rt.L(0n)), Rt.L(8n+r), l) == Some{Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j))} : Maybe<&2, Bool>}}
      t.map(Fw.Log(r), Fw.Whole(r), q1, l, l, s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row}), fw.t.push(q1, f, ds, max, a, s0, k, uw, i, v, row, t, b, y, ea, tw, s, fs, j, es, us, h, cw, bl, ev, size.inj(j, k, dj, dk, Equal.sym(Nat, Nt.Flat.size(k), Nt.Flat.size(j), K.eq.nat(Nt.Flat.size(k), Nt.Flat.size(j), c1)))),
        +o => g => Inl{(yes(Nt.State.test(s, Nt.Test.eq{}, Rt.Block.count(Rt.L(0n)), Rt.L(8n+r), l), Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j)), True{}, wt, c1), g)})
    case Inr{+c1}:
      +r = A.Sh.r(t)
      +w = {Nt.Wd.arr{a, s0, k, uw} : Nt.Wd}
      +l = Fw.Ls2(w, i, v, a, t, b, tw, row, A.Olds.top(us, 2n+b), Nt.Flat.size(j))
      +wt = {fw.whole.test(s, s, w, i, v, a, t, b, tw, row, A.Olds.top(us, 2n+b), Nt.Flat.size(j), Nt.Flat.size(k), r, lr, cw) : {Nt.State.test(s, Nt.Test.eq{}, Rt.Block.count(Rt.L(0n)), Rt.L(8n+r), l) == Some{Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j))} : Maybe<&2, Bool>}}
      t.map(Set.some(), Fw.Whole(r), q1, l, l, s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row}), t.some(q1, f, ds, max, a, s0, k, uw, i, v, row, t, b, y, ea, tw, s, fs, Nt.Wds.snoc(Nt.Wds.snoc(row, Nt.Wd.num{A.Olds.top(us, 2n+b)}), Nt.Wd.num{Nt.Flat.size(j)}), cw, h),
        +o => g => Inr{(yes(Nt.State.test(s, Nt.Test.eq{}, Rt.Block.count(Rt.L(0n)), Rt.L(8n+r), l), Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j)), False{}, wt, c1), g)})

def fw.t.newest(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +uw: Bool, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>,
  +h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1), +cw: Cw(s, Nt.Wd.arr{a, s0, k, uw}, Nt.Flat.size(k)), +bl: Block.of(f, ds, t, b, j, es, us, a, ea), +dk: Sp.Le(k, Nt.Flat.depth()), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +lr: {List.length(&2, Nt.Wd, row) == A.Sh.r(t) : Nat},
  d: Ae.Known(Nat.is_eq(A.Olds.top(us, 2n+b), a))) -> T(Fw.Newest(A.Sh.r(t)), q1, Fw.Ls1(Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, row, A.Olds.top(us, 2n+b)), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row})):
  match bl d:
    case Tuple{+has, Tuple{+at, Tuple{+dj, Tuple{+len, Tuple{+top, Tuple{+size, Tuple{+hi, +ft}}}}}}} Inl{+c1}:
      +r = A.Sh.r(t)
      +u = A.Olds.top(us, 2n+b)
      +n = Nt.Flat.size(j)
      +end = A.Flat.end(f)
      +w = {Nt.Wd.arr{a, s0, k, uw} : Nt.Wd}
      +l = Fw.Ls1(w, i, v, a, t, b, tw, row, u)
      +hf = {facts.eq(q1, f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, h) : {Nt.State.flat(s) == f : Nt.Wd}}
      t.map(Fw.Whole(r), Fw.Newest(r), q1, Fw.Ls2(w, i, v, a, t, b, tw, row, u, n), l, s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row}), fw.t.whole(q1, f, ds, max, a, s0, k, uw, i, v, row, t, b, y, ea, tw, s, fs, j, es, us, h, cw, (has, (at, (dj, (len, (top, (size, (hi, ft))))))), K.eq.nat(u, a, c1), dk, dj, lr, Ae.known(Nat.is_eq(Nt.Flat.size(k), n))),
        +o => g => Inl{(yes(Nt.State.test(s, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(7n+r)), Rt.L(3n), l), Nat.is_eq(u, a), True{}, fw.newest.test(s, w, i, v, a, t, b, tw, row, u, r, lr, ft), c1), (Nt.Wd.num{n}, (Ao.fetch(s, f, Nt.State.exp(s, Rt.Plus(Set.b(), Rt.N(1n)), l), 1n+b, Nt.Wd.num{n}, hf, size.exp(s, w, i, v, a, t, b, tw, Nt.Wds.snoc(row, Nt.Wd.num{u}), Ft.below(1n+b, end, c, L.lin([b, end], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (hi, Unit{}), {==})), Ft.below(b, end, c, L.lin([b, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (hi, Unit{}), {==}))), L.lin([b, end], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (hi, Unit{}), {==}), size), g)))})
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, ft0}}}}}}} Inr{+c1}:
      +ft = {ft0 : {Nt.Nat.fits(A.Olds.top(us, 2n+b)) == True{} : Bool}}
      +r = A.Sh.r(t)
      +l = Fw.Ls1(Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, row, A.Olds.top(us, 2n+b))
      t.map(Set.some(), Fw.Newest(r), q1, l, l, s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row}), t.some(q1, f, ds, max, a, s0, k, uw, i, v, row, t, b, y, ea, tw, s, fs, Nt.Wds.snoc(row, Nt.Wd.num{A.Olds.top(us, 2n+b)}), cw, h),
        +o => g => Inr{(yes(Nt.State.test(s, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(7n+r)), Rt.L(3n), l), Nat.is_eq(A.Olds.top(us, 2n+b), a), False{}, fw.newest.test(s, Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, row, A.Olds.top(us, 2n+b), r, lr, ft), c1), g)})

def fw.t.test(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +uw: Bool, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>,
  +h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1), +bl: Block.of(f, ds, t, b, j, es, us, a, ea), +lr: {List.length(&2, Nt.Wd, row) == A.Sh.r(t) : Nat}) -> T(Fw.Test(A.Sh.r(t)), q1, Ls(Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, row), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row})):
  (_, (+hm, (+hf, (_, (+flat, (+good, _)))))) = h
  (_, (_, (_, (_, (+top, (_, (+hi, _))))))) = bl
  +u = A.Olds.top(us, 2n+b)
  +end = A.Flat.end(f)
  +c = As.flat.cap(f, ds, max, hm, flat)
  +dk = Ac.good.deep(t, k, i, s0, ea, Some{row}, good)
  +w = {Nt.Wd.arr{a, s0, k, uw} : Nt.Wd}
  +l6 = Ls(w, i, v, a, t, b, tw, row)
  t.map(Fw.Newest(A.Sh.r(t)), Fw.Test(A.Sh.r(t)), q1, Fw.Ls1(w, i, v, a, t, b, tw, row, u), l6, s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row}),
    fw.t.newest(q1, f, ds, max, a, s0, k, uw, i, v, row, t, b, y, ea, tw, s, fs, j, es, us, h, count.w(s, a, s0, k, uw, dk), bl, dk, c, lr, Ae.known(Nat.is_eq(u, a))),
    +o => d => (Nt.Wd.num{u}, (Ao.fetch(s, f, Nt.State.exp(s, Set.b(), l6), b, Nt.Wd.num{u}, hf, b.exp(s, w, i, v, a, t, b, tw, row, Ft.below(b, end, c, L.lin([b, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (hi, Unit{}), {==}))), L.lin([b, end], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (hi, Unit{}), {==}), top), d)))

def fw.t.block(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +uw: Bool, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1), +from: Af.Source(ds, t, b, y, a, ea),
  +lr: {List.length(&2, Nt.Wd, row) == A.Sh.r(t) : Nat}) -> T(Fw.Test(A.Sh.r(t)), q1, Ls(Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, row), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row})):
  match y from:
    case A.Blk{+u, +j, +es, +us} Tuple{+has, Tuple{+e0, +at}}:
      +e = {e0 : {u == t : A.Sh}}
      +x = {A.Blk{u, j, es, us} : A.Blk}
      +g = {(%Equal.sym(A.Sh, u, t, e) : Facts(f, ds, max, a, s0, k, i, v, row, _, b, x, ea, s, fs, q1); h) : Facts(f, ds, max, a, s0, k, i, v, row, u, b, x, ea, s, fs, q1)}
      +flat = {facts.mem(q1, f, ds, max, a, s0, k, i, v, row, t, b, x, ea, s, fs, h) : A.Flat.is(f, ds, max)}
      %e : T(Fw.Test(A.Sh.r(_)), q1, Ls(Nt.Wd.arr{a, s0, k, uw}, i, v, a, _, b, tw, row), s, fs, ds, max, k, Ac.Copy.tree(_, k, i, s0, ea, Some{row}))
      fw.t.test(q1, f, ds, max, a, s0, k, uw, i, v, row, u, b, x, ea, tw, s, fs, j, es, us, g, block.of(f, ds, u, b, j, es, us, a, ea, has, at, Ag.flat.reads(ds, f, max, facts.cap(q1, f, ds, max, a, s0, k, i, v, row, t, b, x, ea, s, fs, h), flat), Ag.dir.is(ds, f, max, b, x, flat, has)),
        (%Equal.sym(A.Sh, u, t, e) : {List.length(&2, Nt.Wd, row) == A.Sh.r(_) : Nat}; lr))
    case A.Gap{_} Tuple{_, Tuple{_, at}}:
      K.none.some(List<&2, A.Row()>, T(Fw.Test(A.Sh.r(t)), q1, Ls(Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, row), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row})), ea, at)
    case A.Log{_, _} Tuple{_, Tuple{_, at}}:
      K.none.some(List<&2, A.Row()>, T(Fw.Test(A.Sh.r(t)), q1, Ls(Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, row), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row})), ea, at)

def adr.w(s: Nt.State, +a: Nat, +s0: Nat, +k: Nat, +uw: Bool, +i: Nat, +v: Nt.Wd, h: {Nt.Nat.fits(a) == True{} : Bool}) -> {Nt.State.exp(s, Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), [Nt.Wd.arr{a, s0, k, uw}, Nt.Wd.num{i}, v]) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      O.fit.yes(Nt.Wd.adr{a}, Nt.Nat.fits(a), h)

def width.exp(s: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +ft: {Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool}) -> {Nt.State.exp(s, Rt.Shape.width(Rt.L(4n)), [w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}, A.Sh.wd(t, b)]) == Some{Nt.Wd.num{A.Sh.r(t)}} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      Ag.sh.size(t, b, ft)

def val.exp(s: Nt.State, +ls: List<&2, Nt.Wd>, +v: Nt.Wd, h: {Nt.Wds.get(ls, 2n) == Some{v} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exps(s, [Rt.L(2n)], ls) == Some{[v]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      Ao.cons(Nt.Wds.get(ls, 2n), v, Some{Nil{}}, Nil{}, h, {==})

# what is known of an array before its elements change
def Set.good(+t: A.Sh, +k: Nat, +i: Nat, +s0: Nat, +ea: List<&2, A.Row()>) -> Data:
  Sp.And(Sp.Le(k, Nt.Flat.depth()), Sp.And(Sp.Le(1n+i, Nt.Flat.size(k)), Sp.Le(Nat.add(Nt.Flat.size(k), s0), A.Els.len(ea))))

def Known(+ds: List<&2, A.Blk>, +t: A.Sh, +k: Nat, +i: Nat, +s0: Nat, +ea: List<&2, A.Row()>, +b: Nat, +y: A.Blk, +a: Nat) -> Data:
  Sp.And(Set.good(t, k, i, s0, ea), Sp.And(A.Sh.fine(t), Sp.And(A.Els.fine(A.Sh.r(t), ea), Af.Source(ds, t, b, y, a, ea))))

def none.does(+q: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> D.Does(Set.shaped(), q, Ls(w, i, v, a, t, b, Nt.Wd.none{}, Nil{}), s, fs, Nt.Res.ret{Nt.Wd.none{}, s}):
  +l = Ls(w, i, v, a, t, b, Nt.Wd.none{}, Nil{})
  Inl{(Ar.none.test(s, 6n, Nt.Wd.none{}, True{}, l, {==}, {==}), Ar.ret.does(s, q, Nt.Wd.none{}, l, fs))}

def some.does(+q: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +u: A.Sh, +c: Nat, +ou: Bool, +s: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res, g: D.Does(Set.alike(), q, Ls(w, i, v, a, t, b, A.Sh.word(u, c, ou), Nil{}), s, fs, o)) -> D.Does(Set.shaped(), q, Ls(w, i, v, a, t, b, A.Sh.word(u, c, ou), Nil{}), s, fs, o):
  Inr{(Ar.none.test(s, 6n, A.Sh.word(u, c, ou), False{}, Ls(w, i, v, a, t, b, A.Sh.word(u, c, ou), Nil{}), {==}, An2.sh.some(u, c, ou)), g)}

# the result when the shapes are the same
def set.same(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +uw: Bool, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +u: A.Sh, +c: Nat, +ou: Bool, +s: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res, +h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1),
  goes: Ali.Goes(Set.test(), Set.alike(), q1, Ls(Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, A.Sh.word(u, c, ou), Nil{}), s, fs), g: @+x: Nt.Res -> D.Does(Set.shaped(), q1, Ls(Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, A.Sh.word(u, c, ou), Nil{}), s, fs, x) -> {o == x : Nt.Res}) -> Ad2.Tries(ds, max, s, o, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row})):
  +w = {Nt.Wd.arr{a, s0, k, uw} : Nt.Wd}
  +l = Ls(w, i, v, a, t, b, A.Sh.word(u, c, ou), Nil{})
  t.to(Set.shaped(), q1, l, s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row}), o,
    t.map(Set.test(), Set.shaped(), q1, l, l, s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row}), t.block(q1, f, ds, max, a, s0, k, uw, i, v, row, t, b, y, ea, A.Sh.word(u, c, ou), s, fs, h, facts.from(q1, f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, h)), +x => d => some.does(q1, w, i, v, a, t, b, u, c, ou, s, fs, x, goes(x)(d))), g)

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
      True{}
    case False{}:
      b

def Fw.is_in(+r: Nat, ks: List<&2, Nat>) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{+k, rest}:
      Fw.or(Nat.is_eq(r, k), Fw.is_in(r, rest))

def fw.or.l(a: Bool, +b: Bool, h: {Fw.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      K.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def fw.or.r(a: Bool, +b: Bool, h: {Fw.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      K.ft({b == False{} : Bool}, h)
    case False{}:
      h

def fw.or.no(a: Bool, +b: Bool, e: {a == False{} : Bool}, h: {Fw.or(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      K.ft({b == True{} : Bool}, e)
    case False{}:
      h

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
  +hn: {Fw.is_in(A.Sh.r(t), ks) == False{} : Bool}, d: D.Does(m, q, Fw.L6(w, i, v, a, t, b), s, fs, x)) -> D.Does(Rt.Set.widths(ks, m), q, Fw.L6(w, i, v, a, t, b), s, fs, x):
  match ks:
    case Nil{}:
      d
    case Con{+k, +rest}:
      +r = A.Sh.r(t)
      Inr{(yes(Nt.State.test(s, Nt.Test.eq{}, Rt.L(5n), Rt.N(k), Fw.L6(w, i, v, a, t, b)), Nat.is_eq(r, k), False{}, fw.test.r(s, w, i, v, a, t, b, k), fw.or.l(Nat.is_eq(r, k), Fw.is_in(r, rest), hn)),
        fw.widths.miss(rest, m, q, w, i, v, a, t, b, s, fs, x, fw.or.r(Nat.is_eq(r, k), Fw.is_in(r, rest), hn), d))}

# the width of the shape is one of ks
def fw.widths.hit(ks: List<&2, Nat>, +m: Nt.Ins, +q: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +x: Nt.Res,
  +eqs: Fw.Eqs(A.Sh.r(t), ks), +hy: {Fw.is_in(A.Sh.r(t), ks) == True{} : Bool}, d: D.Does(Rt.Set.width(A.Sh.r(t)), q, Fw.L6(w, i, v, a, t, b), s, fs, x)) -> D.Does(Rt.Set.widths(ks, m), q, Fw.L6(w, i, v, a, t, b), s, fs, x):
  match ks eqs:
    case Nil{} _:
      K.ft(D.Does(Rt.Set.widths(Nil{}, m), q, Fw.L6(w, i, v, a, t, b), s, fs, x), Equal.sym(Bool, False{}, True{}, hy))
    case Con{+k, +rest} Tuple{Inl{+e}, _}:
      +r = A.Sh.r(t)
      Inl{(yes(Nt.State.test(s, Nt.Test.eq{}, Rt.L(5n), Rt.N(k), Fw.L6(w, i, v, a, t, b)), Nat.is_eq(r, k), True{}, fw.test.r(s, w, i, v, a, t, b, k), e),
        (%K.eq.nat(r, k, e) : D.Does(Rt.Set.width(_), q, Fw.L6(w, i, v, a, t, b), s, fs, x); d))}
    case Con{+k, +rest} Tuple{Inr{+e}, +more}:
      +r = A.Sh.r(t)
      Inr{(yes(Nt.State.test(s, Nt.Test.eq{}, Rt.L(5n), Rt.N(k), Fw.L6(w, i, v, a, t, b)), Nat.is_eq(r, k), False{}, fw.test.r(s, w, i, v, a, t, b, k), e),
        fw.widths.hit(rest, m, q, w, i, v, a, t, b, s, fs, x, more, fw.or.no(Nat.is_eq(r, k), Fw.is_in(r, rest), e, hy), d))}

# why the code goes the old way
def Fw.Slow(+v: Nt.Wd, +r: Nat) -> Data:
  Sp.Alt(Ash.Ptr.no(v), Sp.And({Nt.Test.run(Nt.Test.ptr{}, v, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>},
    Sp.Alt({Nt.Test.run(Nt.Test.is_ctor{}, v, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
      Sp.And({Nt.Test.run(Nt.Test.is_ctor{}, v, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}, {Fw.is_in(r, Rt.Set.ks()) == False{} : Bool}))))

def fw.slow(+q: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +x: Nt.Res, +sl: Fw.Slow(v, A.Sh.r(t)), d: D.Does(Rt.Set.slow(), q, Fw.L6(w, i, v, a, t, b), s, fs, x)) ->
  D.Does(Fw.Body(), q, Fw.L6(w, i, v, a, t, b), s, fs, x):
  match sl:
    case Inl{+np}:
      Inr{(fw.test.v(s, Nt.Test.ptr{}, w, i, v, a, t, b, False{}, np), d)}
    case Inr{Tuple{+yp, Inl{+nc}}}:
      Inl{(fw.test.v(s, Nt.Test.ptr{}, w, i, v, a, t, b, True{}, yp), Inr{(fw.test.v(s, Nt.Test.is_ctor{}, w, i, v, a, t, b, False{}, nc), d)})}
    case Inr{Tuple{+yp, Inr{Tuple{+yc, +nin}}}}:
      Inl{(fw.test.v(s, Nt.Test.ptr{}, w, i, v, a, t, b, True{}, yp), Inl{(fw.test.v(s, Nt.Test.is_ctor{}, w, i, v, a, t, b, True{}, yc), fw.widths.miss(Rt.Set.ks(), Rt.Set.slow(), q, w, i, v, a, t, b, s, fs, x, nin, d))})}

def fw.fast(+q: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +x: Nt.Res, +yp: {Nt.Test.run(Nt.Test.ptr{}, v, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>},
  +yc: {Nt.Test.run(Nt.Test.is_ctor{}, v, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}, +hy: {Fw.is_in(A.Sh.r(t), Rt.Set.ks()) == True{} : Bool}, d: D.Does(Rt.Set.width(A.Sh.r(t)), q, Fw.L6(w, i, v, a, t, b), s, fs, x)) ->
  D.Does(Fw.Body(), q, Fw.L6(w, i, v, a, t, b), s, fs, x):
  Inl{(fw.test.v(s, Nt.Test.ptr{}, w, i, v, a, t, b, True{}, yp), Inl{(fw.test.v(s, Nt.Test.is_ctor{}, w, i, v, a, t, b, True{}, yc),
    fw.widths.hit(Rt.Set.ks(), Rt.Set.slow(), q, w, i, v, a, t, b, s, fs, x, fw.eqs(A.Sh.r(t), Rt.Set.ks()), hy, d))})}

def set.head(+q: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res, found: Set.found(fs), e: {Nt.State.exp(s, Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), [w, Nt.Wd.num{i}, v]) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>},
  g: {Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, Rt.L(3n), [w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}])) == Some{A.Sh.wd(t, b)} : Maybe<&2, Nt.Wd>}, r: {Nt.State.exp(s, Rt.Shape.width(Rt.L(4n)), [w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}, A.Sh.wd(t, b)]) == Some{Nt.Wd.num{A.Sh.r(t)}} : Maybe<&2, Nt.Wd>},
  d: D.Does(Fw.Body(), q, Fw.L6(w, i, v, a, t, b), s, fs, o)) -> {Set.run(1n+q, w, i, v, s, fs) == o : Nt.Res}:
  D.fun.run(Rt.Fun.array.set(), q, [w, Nt.Wd.num{i}, v], s, fs, o, set.fun(fs, found), {==}, (Nt.Wd.adr{a}, (e, (A.Sh.wd(t, b), (g, (Nt.Wd.num{A.Sh.r(t)}, (r, d)))))))

# the first steps, which give the address of w, its shape and the words of an element
def Heads(+s: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat) -> Data:
  Sp.And({Nt.State.exp(s, Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), [w, Nt.Wd.num{i}, v]) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>},
    Sp.And({Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, Rt.L(3n), [w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}])) == Some{A.Sh.wd(t, b)} : Maybe<&2, Nt.Wd>}, Sp.And({Nt.State.exp(s, Rt.Shape.width(Rt.L(4n)), [w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}, A.Sh.wd(t, b)]) == Some{Nt.Wd.num{A.Sh.r(t)}} : Maybe<&2, Nt.Wd>},
      {Nt.State.exps(s, [Rt.L(2n)], [w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}, A.Sh.wd(t, b), Nt.Wd.num{A.Sh.r(t)}]) == Some{[v]} : Maybe<&2, List<&2, Nt.Wd>>})))

def head.of(+q: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res, found: Set.found(fs), hd: Heads(s, w, i, v, a, t, b), e: {Ash.Shape.run(q, v, s, fs) == Nt.Res.ret{tw, s} : Nt.Res},
  d: D.Does(Set.shaped(), q, Ls(w, i, v, a, t, b, tw, Nil{}), s, fs, o), +sl: Fw.Slow(v, A.Sh.r(t))) -> {Set.run(1n+q, w, i, v, s, fs) == o : Nt.Res}:
  (e1, (e2, (e3, e4))) = hd
  set.head(q, w, i, v, a, t, b, s, fs, o, found, e1, e2, e3, fw.slow(q, w, i, v, a, t, b, s, fs, o, sl, ([v], (tw, (s, (e4, (e, d)))))))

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
def known.some(+s: Nt.State, v: Nt.Wd, h: Ash.Known(s, v)) -> {Nt.Exp.test.run(Nt.Test.none{}, Some{v}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}:
  match v h:
    case Nt.Wd.none{} Inl{e}:
      K.ff({Nt.Exp.test.run(Nt.Test.none{}, Some{Nt.Wd.none{}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, e)
    case Nt.Wd.none{} Inr{Tuple{+t, Tuple{+a, Tuple{+o, Tuple{e, _}}}}}:
      K.ff({Nt.Exp.test.run(Nt.Test.none{}, Some{Nt.Wd.none{}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, (%Equal.sym(Nt.Wd, Nt.Wd.none{}, Nt.Wd.ptr{t, True{}, a, o}, e) : {False{} == Is.none(_) : Bool}; {==}))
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
    case Nt.Wd.hdr{+n, +f} Inl{e}:
      K.ff({Nt.Exp.test.run(Nt.Test.none{}, Some{Nt.Wd.hdr{n, f}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, e)
    case Nt.Wd.hdr{+n, +f} Inr{Tuple{+t, Tuple{+a, Tuple{+o, Tuple{e, _}}}}}:
      K.ff({Nt.Exp.test.run(Nt.Test.none{}, Some{Nt.Wd.hdr{n, f}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, (%Equal.sym(Nt.Wd, Nt.Wd.hdr{n, f}, Nt.Wd.ptr{t, True{}, a, o}, e) : {False{} == Is.none(_) : Bool}; {==}))
    case Nt.Wd.fwd{+n} Inl{e}:
      K.ff({Nt.Exp.test.run(Nt.Test.none{}, Some{Nt.Wd.fwd{n}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, e)
    case Nt.Wd.fwd{+n} Inr{Tuple{+t, Tuple{+a, Tuple{+o, Tuple{e, _}}}}}:
      K.ff({Nt.Exp.test.run(Nt.Test.none{}, Some{Nt.Wd.fwd{n}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, (%Equal.sym(Nt.Wd, Nt.Wd.fwd{n}, Nt.Wd.ptr{t, True{}, a, o}, e) : {False{} == Is.none(_) : Bool}; {==}))
    case Nt.Wd.adr{+n} Inl{e}:
      K.ff({Nt.Exp.test.run(Nt.Test.none{}, Some{Nt.Wd.adr{n}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, e)
    case Nt.Wd.adr{+n} Inr{Tuple{+t, Tuple{+a, Tuple{+o, Tuple{e, _}}}}}:
      K.ff({Nt.Exp.test.run(Nt.Test.none{}, Some{Nt.Wd.adr{n}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, (%Equal.sym(Nt.Wd, Nt.Wd.adr{n}, Nt.Wd.ptr{t, True{}, a, o}, e) : {False{} == Is.none(_) : Bool}; {==}))
    case Nt.Wd.num{+n} Inl{e}:
      K.ff({Nt.Exp.test.run(Nt.Test.none{}, Some{Nt.Wd.num{n}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, e)
    case Nt.Wd.num{+n} Inr{Tuple{+t, Tuple{+a, Tuple{+o, Tuple{e, _}}}}}:
      K.ff({Nt.Exp.test.run(Nt.Test.none{}, Some{Nt.Wd.num{n}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, (%Equal.sym(Nt.Wd, Nt.Wd.num{n}, Nt.Wd.ptr{t, True{}, a, o}, e) : {False{} == Is.none(_) : Bool}; {==}))
    case Nt.Wd.arr{_, _, _, _} _:
      {==}
    case Nt.Wd.flat{+n, +m} Inl{e}:
      K.ff({Nt.Exp.test.run(Nt.Test.none{}, Some{Nt.Wd.flat{n, m}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, e)
    case Nt.Wd.flat{+n, +m} Inr{Tuple{+t, Tuple{+a, Tuple{+o, Tuple{e, _}}}}}:
      K.ff({Nt.Exp.test.run(Nt.Test.none{}, Some{Nt.Wd.flat{n, m}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, (%Equal.sym(Nt.Wd, Nt.Wd.flat{n, m}, Nt.Wd.ptr{t, True{}, a, o}, e) : {False{} == Is.none(_) : Bool}; {==}))
    case Nt.Wd.slot{+n, +m} Inl{e}:
      K.ff({Nt.Exp.test.run(Nt.Test.none{}, Some{Nt.Wd.slot{n, m}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, e)
    case Nt.Wd.slot{+n, +m} Inr{Tuple{+t, Tuple{+a, Tuple{+o, Tuple{e, _}}}}}:
      K.ff({Nt.Exp.test.run(Nt.Test.none{}, Some{Nt.Wd.slot{n, m}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, (%Equal.sym(Nt.Wd, Nt.Wd.slot{n, m}, Nt.Wd.ptr{t, True{}, a, o}, e) : {False{} == Is.none(_) : Bool}; {==}))
    case Nt.Wd.raw{+n} Inl{e}:
      K.ff({Nt.Exp.test.run(Nt.Test.none{}, Some{Nt.Wd.raw{n}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, e)
    case Nt.Wd.raw{+n} Inr{Tuple{+t, Tuple{+a, Tuple{+o, Tuple{e, _}}}}}:
      K.ff({Nt.Exp.test.run(Nt.Test.none{}, Some{Nt.Wd.raw{n}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, (%Equal.sym(Nt.Wd, Nt.Wd.raw{n}, Nt.Wd.ptr{t, True{}, a, o}, e) : {False{} == Is.none(_) : Bool}; {==}))

def set.cases(+p: Nat, +a: Nat, +s0: Nat, +k: Nat, +uw: Bool, +i: Nat, +v: Nt.Wd, +ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Set.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +deep: Sp.Le(k, Nt.Flat.depth()), +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +le: Sp.Le(Nat.add(Nt.Flat.size(k), s0), A.Els.len(ea)), +sh: A.Sh.fine(t), +fe: A.Els.fine(A.Sh.r(t), ea), +from: Af.Source(ds, t, b, y, a, ea),
  +steps: Sp.Le(Ac.Steps(max), p), +ft: {Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool},
  +hd: Heads(s, Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b),
  +some: {Nt.Exp.test.run(Nt.Test.none{}, Some{v}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, +h: Ash.Shaped(s, v, Ash.Shape.run(p, v, s, fs)), +sl: Fw.Slow(v, A.Sh.r(t))) ->
  An2.Made(v, ds, max, s, Set.run(1n+p, Nt.Wd.arr{a, s0, k, uw}, i, v, s, fs), k, An2.Act.put{i, A.Els.tree(t, k, s0, ea)}):
  match h:
    case Inl{e}:
      Inl{head.of(p, Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, Nt.Wd.none{}, s, fs, Nt.Res.ret{Nt.Wd.none{}, s}, found, hd, e, none.does(p, Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, s, fs), sl)}
    case Inr{Tuple{+u, Tuple{+c, Tuple{+row, Tuple{+e, Tuple{+el, Tuple{+val, Tuple{+su, +sc}}}}}}}}:
      +w = {Nt.Wd.arr{a, s0, k, uw} : Nt.Wd}
      +l = Ls(w, i, v, a, t, b, A.Sh.word(u, c, Nt.Wd.u(v)), Nil{})
      +o = Set.run(1n+p, w, i, v, s, fs)
      +z = A.Els.tree(t, k, s0, ea)
      Ali.alike.run(An2.Made(v, ds, max, s, o, k, An2.Act.put{i, z}), 4n, 6n, t, b, False{}, u, c, Nt.Wd.u(v), Set.test(), Rt.Ret(Nt.Wd.none{}), p, l, s, fs, {==}, {==}, ft, Ac.sh.fits(u, su),
        +eq => goes => Inr{(u, (row, ((el, sc), tries.sh(t, u, row, ds, max, s, o, k, i, z, eq, set.same(p, f, ds, max, a, s0, k, uw, i, v, row, t, b, y, ea, u, c, Nt.Wd.u(v), s, fs, o,
          (found, (hm, (hf, (hx, (flat, ((deep, ((lt, row.sh(t, u, row, eq, sc)), (le, (sh, fe)))), (from, (steps, (some, val))))))))), goes, +x => d => head.of(p, w, i, v, a, t, b, A.Sh.word(u, c, Nt.Wd.u(v)), s, fs, x, found, hd, e, d, sl))))))},
        goes => Inl{head.of(p, w, i, v, a, t, b, A.Sh.word(u, c, Nt.Wd.u(v)), s, fs, Nt.Res.ret{Nt.Wd.none{}, s}, found, hd, e, some.does(p, w, i, v, a, t, b, u, c, Nt.Wd.u(v), s, fs, Nt.Res.ret{Nt.Wd.none{}, s}, goes(Nt.Res.ret{Nt.Wd.none{}, s})(Ar.ret.does(s, p, Nt.Wd.none{}, l, fs))), sl)})

# The code for an element of k fields, whole
# ------------------------------------------

def fw.adr.v(s: Nt.State, +w: Nt.Wd, +i: Nat, +a: Nat, +t: A.Sh, +b: Nat, +c: Nt.Cell, +av: Nat, +uv: Bool, +fa: {Nt.Nat.fits(av) == True{} : Bool}) ->
  {Nt.State.exp(s, Rt.Op1(Nt.Op.adr{}, Rt.L(2n)), Fw.L6(w, i, Nt.Wd.ptr{c, True{}, av, uv}, a, t, b)) == Some{Nt.Wd.adr{av}} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      O.fit.yes(Nt.Wd.adr{av}, Nt.Nat.fits(av), fa)

# the run of the code for an element of the width of the shape
def fw.top(+p: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +x: Nt.Res, +found: Set.found(fs), +hd: Heads(s, w, i, v, a, t, b),
  +yp: {Nt.Test.run(Nt.Test.ptr{}, v, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}, +yc: {Nt.Test.run(Nt.Test.is_ctor{}, v, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}, +hy: {Fw.is_in(A.Sh.r(t), Rt.Set.ks()) == True{} : Bool},
  d: D.Does(Rt.Set.width(A.Sh.r(t)), p, Fw.L6(w, i, v, a, t, b), s, fs, x)) -> {Set.run(1n+p, w, i, v, s, fs) == x : Nt.Res}:
  (e1, (e2, (e3, _))) = hd
  set.head(p, w, i, v, a, t, b, s, fs, x, found, e1, e2, e3, fw.fast(p, w, i, v, a, t, b, s, fs, x, yp, yc, hy, d))

# how the tests of the fields end
def Fw.Fin(+o: Nt.Res, +r: Nat, +p: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Type:
  @+x: Nt.Res -> D.Does(Rt.Set.fine(r, 0n, Fw.Test(r)), p, ls, s, fs, x) -> {o == x : Nt.Res}

# the fields are scalars: the code runs on with them
def fw.width.fine(+p: Nat, +a: Nat, +s0: Nat, +k: Nat, +uw: Bool, +i: Nat, +kk: List<&2, Word(8n)>, +rv: Nat, +av: Nat, +uv: Bool, +ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Set.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +deep: Sp.Le(k, Nt.Flat.depth()), +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +le: Sp.Le(Nat.add(Nt.Flat.size(k), s0), A.Els.len(ea)), +sh: A.Sh.fine(t), +fe: A.Els.fine(A.Sh.r(t), ea), +from: Af.Source(ds, t, b, y, a, ea),
  +steps: Sp.Le(Ac.Steps(max), p), +ft: {Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool}, +hd: Heads(s, Nt.Wd.arr{a, s0, k, uw}, i, Nt.Wd.ptr{Nt.Cell.ctor{kk, rv}, True{}, av, uv}, a, t, b),
  +some: {Nt.Exp.test.run(Nt.Test.none{}, Some{Nt.Wd.ptr{Nt.Cell.ctor{kk, rv}, True{}, av, uv}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, +hy: {Fw.is_in(A.Sh.r(t), Rt.Set.ks()) == True{} : Bool}, +row: List<&2, Nt.Wd>, +lo: Sp.Le(2n, av), +fa: {Nt.Nat.fits(av) == True{} : Bool}, +cells: Aw.Cells(s, row, av), +len: {List.length(&2, Nt.Wd, row) == rv : Nat},
  +eq: {t == A.Sh{kk, rv, True{}} : A.Sh}, +lenr: {List.length(&2, Nt.Wd, row) == A.Sh.r(t) : Nat}, +rf: A.Row.fine(row),
  go: @+o: Nt.Res -> D.Does(Fw.Test(A.Sh.r(t)), p, Fw.App(Ls(Nt.Wd.arr{a, s0, k, uw}, i, Nt.Wd.ptr{Nt.Cell.ctor{kk, rv}, True{}, av, uv}, a, t, b, Nt.Wd.adr{av}, Nil{}), row), s, fs, o) -> D.Does(Rt.Set.fine(A.Sh.r(t), 0n, Fw.Test(A.Sh.r(t))), p, Ls(Nt.Wd.arr{a, s0, k, uw}, i, Nt.Wd.ptr{Nt.Cell.ctor{kk, rv}, True{}, av, uv}, a, t, b, Nt.Wd.adr{av}, Nil{}), s, fs, o), fn: Fw.Fin(Set.run(1n+p, Nt.Wd.arr{a, s0, k, uw}, i, Nt.Wd.ptr{Nt.Cell.ctor{kk, rv}, True{}, av, uv}, s, fs), A.Sh.r(t), p, Ls(Nt.Wd.arr{a, s0, k, uw}, i, Nt.Wd.ptr{Nt.Cell.ctor{kk, rv}, True{}, av, uv}, a, t, b, Nt.Wd.adr{av}, Nil{}), s, fs)) -> An2.Made(Nt.Wd.ptr{Nt.Cell.ctor{kk, rv}, True{}, av, uv}, ds, max, s, Set.run(1n+p, Nt.Wd.arr{a, s0, k, uw}, i, Nt.Wd.ptr{Nt.Cell.ctor{kk, rv}, True{}, av, uv}, s, fs), k, An2.Act.put{i, A.Els.tree(t, k, s0, ea)}):
  +u = {A.Sh{kk, rv, True{}} : A.Sh}
  +w = {Nt.Wd.arr{a, s0, k, uw} : Nt.Wd}
  +v = {Nt.Wd.ptr{Nt.Cell.ctor{kk, rv}, True{}, av, uv} : Nt.Wd}
  +o = Set.run(1n+p, w, i, v, s, fs)
  +z = A.Els.tree(t, k, s0, ea)
  +facts = {(found, (hm, (hf, (hx, (flat, ((deep, ((lt, (lenr, rf)), (le, (sh, fe)))), (from, (steps, (some, Inr{(Nt.Cell.ctor{kk, rv}, (True{}, (av, (uv, ({==}, ((lo, fa), cells))))))}))))))))) : Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, p)}
  Inr{(u, (row, ((Inr{(kk, (rv, (av, (uv, ({==}, ({==}, cells))))))}, (len, rf)), tries.sh(t, u, row, ds, max, s, o, k, i, z, eq,
    t.to(Fw.Test(A.Sh.r(t)), p, Ls(w, i, v, a, t, b, Nt.Wd.adr{av}, row), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row}), o, fw.t.block(p, f, ds, max, a, s0, k, uw, i, v, row, t, b, y, ea, Nt.Wd.adr{av}, s, fs, facts, from, lenr),
      +x => d => fn(x, go(x, d)))))))}

# the shapes are the same: the tests of the fields
def fw.width.yes(+p: Nat, +a: Nat, +s0: Nat, +k: Nat, +uw: Bool, +i: Nat, +kk: List<&2, Word(8n)>, +rv: Nat, +av: Nat, +uv: Bool, +ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Set.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +deep: Sp.Le(k, Nt.Flat.depth()), +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +le: Sp.Le(Nat.add(Nt.Flat.size(k), s0), A.Els.len(ea)), +sh: A.Sh.fine(t), +fe: A.Els.fine(A.Sh.r(t), ea), +from: Af.Source(ds, t, b, y, a, ea),
  +steps: Sp.Le(Ac.Steps(max), p), +ft: {Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool}, +hd: Heads(s, Nt.Wd.arr{a, s0, k, uw}, i, Nt.Wd.ptr{Nt.Cell.ctor{kk, rv}, True{}, av, uv}, a, t, b),
  +some: {Nt.Exp.test.run(Nt.Test.none{}, Some{Nt.Wd.ptr{Nt.Cell.ctor{kk, rv}, True{}, av, uv}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, +hy: {Fw.is_in(A.Sh.r(t), Rt.Set.ks()) == True{} : Bool}, +ins: Ash.Inside(s, Nt.Cell.ctor{kk, rv}, av), +eq: {t == A.Sh{kk, rv, True{}} : A.Sh},
  goes: Ali.Goes(Nt.Ins.let{Rt.Op1(Nt.Op.adr{}, Rt.L(2n)), Rt.Set.fine(A.Sh.r(t), 0n, Fw.Test(A.Sh.r(t)))}, Ali.If(4n, 2n, Nt.Ins.let{Rt.Op1(Nt.Op.adr{}, Rt.L(2n)), Rt.Set.fine(A.Sh.r(t), 0n, Fw.Test(A.Sh.r(t)))}, Rt.Ret(Nt.Wd.none{})), p, Fw.L6(Nt.Wd.arr{a, s0, k, uw}, i, Nt.Wd.ptr{Nt.Cell.ctor{kk, rv}, True{}, av, uv}, a, t, b), s, fs)) -> An2.Made(Nt.Wd.ptr{Nt.Cell.ctor{kk, rv}, True{}, av, uv}, ds, max, s, Set.run(1n+p, Nt.Wd.arr{a, s0, k, uw}, i, Nt.Wd.ptr{Nt.Cell.ctor{kk, rv}, True{}, av, uv}, s, fs), k, An2.Act.put{i, A.Els.tree(t, k, s0, ea)}):
  (+row, ((+one, +fr), (+len, ((+lo, +fa), (+cells, +vals))))) = ins
  +u = {A.Sh{kk, rv, True{}} : A.Sh}
  +w = {Nt.Wd.arr{a, s0, k, uw} : Nt.Wd}
  +v = {Nt.Wd.ptr{Nt.Cell.ctor{kk, rv}, True{}, av, uv} : Nt.Wd}
  +o = Set.run(1n+p, w, i, v, s, fs)
  +r = A.Sh.r(t)
  +l7 = Ls(Nt.Wd.arr{a, s0, k, uw}, i, Nt.Wd.ptr{Nt.Cell.ctor{kk, rv}, True{}, av, uv}, a, t, b, Nt.Wd.adr{av}, Nil{})
  +ex = fw.adr.v(s, w, i, a, t, b, Nt.Cell.ctor{kk, rv}, av, uv, fa)
  +lenr = {Equal.trans(Nat, List.length(&2, Nt.Wd, row), rv, r, len, Equal.sym(Nat, r, rv, Equal.cong(A.Sh, Nat, x => A.Sh.r(x), t, u, eq))) : {List.length(&2, Nt.Wd, row) == r : Nat}}
  fw.fine.run(Fw.Fin(Set.run(1n+p, Nt.Wd.arr{a, s0, k, uw}, i, Nt.Wd.ptr{Nt.Cell.ctor{kk, rv}, True{}, av, uv}, s, fs), A.Sh.r(t), p, Ls(Nt.Wd.arr{a, s0, k, uw}, i, Nt.Wd.ptr{Nt.Cell.ctor{kk, rv}, True{}, av, uv}, a, t, b, Nt.Wd.adr{av}, Nil{}), s, fs) -> An2.Made(Nt.Wd.ptr{Nt.Cell.ctor{kk, rv}, True{}, av, uv}, ds, max, s, Set.run(1n+p, Nt.Wd.arr{a, s0, k, uw}, i, Nt.Wd.ptr{Nt.Cell.ctor{kk, rv}, True{}, av, uv}, s, fs), k, An2.Act.put{i, A.Els.tree(t, k, s0, ea)}), r, row, 0n, av, l7, s, fs, Fw.Test(r), p, {==}, {==}, lenr, cells, vals, fw.knowns(row),
    rf => go => fn => fw.width.fine(p, a, s0, k, uw, i, kk, rv, av, uv, ds, t, b, y, ea, max, s, f, fs, found, hm, hf, hx, flat, deep, lt, le, sh, fe, from, steps, ft, hd, some, hy, row, lo, fa, cells, len, eq, lenr, rf, go, fn),
    d => fn => Inl{fn(Nt.Res.ret{Nt.Wd.none{}, s}, d)})({(+x => d => fw.top(p, w, i, v, a, t, b, s, fs, x, found, hd, {==}, {==}, hy, goes(x)((Nt.Wd.adr{av}, (ex, d))))) : Fw.Fin(Set.run(1n+p, Nt.Wd.arr{a, s0, k, uw}, i, Nt.Wd.ptr{Nt.Cell.ctor{kk, rv}, True{}, av, uv}, s, fs), A.Sh.r(t), p, Ls(Nt.Wd.arr{a, s0, k, uw}, i, Nt.Wd.ptr{Nt.Cell.ctor{kk, rv}, True{}, av, uv}, a, t, b, Nt.Wd.adr{av}, Nil{}), s, fs)})

# the element is a cell of k fields, for k the width of the shape
def fw.width.made(+p: Nat, +a: Nat, +s0: Nat, +k: Nat, +uw: Bool, +i: Nat, +kk: List<&2, Word(8n)>, +rv: Nat, +av: Nat, +uv: Bool, +ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Set.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +deep: Sp.Le(k, Nt.Flat.depth()), +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +le: Sp.Le(Nat.add(Nt.Flat.size(k), s0), A.Els.len(ea)), +sh: A.Sh.fine(t), +fe: A.Els.fine(A.Sh.r(t), ea), +from: Af.Source(ds, t, b, y, a, ea),
  +steps: Sp.Le(Ac.Steps(max), p), +ft: {Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool}, +hd: Heads(s, Nt.Wd.arr{a, s0, k, uw}, i, Nt.Wd.ptr{Nt.Cell.ctor{kk, rv}, True{}, av, uv}, a, t, b),
  +some: {Nt.Exp.test.run(Nt.Test.none{}, Some{Nt.Wd.ptr{Nt.Cell.ctor{kk, rv}, True{}, av, uv}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, +hy: {Fw.is_in(A.Sh.r(t), Rt.Set.ks()) == True{} : Bool}, +ins: Ash.Inside(s, Nt.Cell.ctor{kk, rv}, av)) -> An2.Made(Nt.Wd.ptr{Nt.Cell.ctor{kk, rv}, True{}, av, uv}, ds, max, s, Set.run(1n+p, Nt.Wd.arr{a, s0, k, uw}, i, Nt.Wd.ptr{Nt.Cell.ctor{kk, rv}, True{}, av, uv}, s, fs), k, An2.Act.put{i, A.Els.tree(t, k, s0, ea)}):
  (_, ((_, +fr), _)) = ins
  +u = {A.Sh{kk, rv, True{}} : A.Sh}
  +w = {Nt.Wd.arr{a, s0, k, uw} : Nt.Wd}
  +v = {Nt.Wd.ptr{Nt.Cell.ctor{kk, rv}, True{}, av, uv} : Nt.Wd}
  +l6 = Fw.L6(w, i, v, a, t, b)
  +r = A.Sh.r(t)
  +h = {Nt.Ins.let{Rt.Op1(Nt.Op.adr{}, Rt.L(2n)), Rt.Set.fine(r, 0n, Fw.Test(r))} : Nt.Ins}
  Ali.alike.run(An2.Made(Nt.Wd.ptr{Nt.Cell.ctor{kk, rv}, True{}, av, uv}, ds, max, s, Set.run(1n+p, Nt.Wd.arr{a, s0, k, uw}, i, Nt.Wd.ptr{Nt.Cell.ctor{kk, rv}, True{}, av, uv}, s, fs), k, An2.Act.put{i, A.Els.tree(t, k, s0, ea)}), 4n, 2n, t, b, False{}, u, av, uv, h, Rt.Ret(Nt.Wd.none{}), p, l6, s, fs, {==}, Equal.cong(Nt.Wd, Maybe<&2, Nt.Wd>, x => Some{x}, v, A.Sh.word(A.Sh{kk, rv, True{}}, av, uv), Ash.word.ptr(kk, rv, av, uv)), ft, fr,
    +eq => goes => fw.width.yes(p, a, s0, k, uw, i, kk, rv, av, uv, ds, t, b, y, ea, max, s, f, fs, found, hm, hf, hx, flat, deep, lt, le, sh, fe, from, steps, ft, hd, some, hy, ins, eq, goes),
    goes => Inl{fw.top(p, w, i, v, a, t, b, s, fs, Nt.Res.ret{Nt.Wd.none{}, s}, found, hd, {==}, {==}, hy, goes(Nt.Res.ret{Nt.Wd.none{}, s})(Ar.ret.does(s, p, Nt.Wd.none{}, l6, fs)))})

# the shape run, for the old way
def Fw.Shape(+p: Nat, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Ash.Shape.run(p, v, s, fs)

def set.pick.ctor(+p: Nat, +a: Nat, +s0: Nat, +k: Nat, +uw: Bool, +i: Nat, +kk: List<&2, Word(8n)>, +rv: Nat, +av: Nat, +uv: Bool, +v: Nt.Wd, +ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Set.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +deep: Sp.Le(k, Nt.Flat.depth()), +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +le: Sp.Le(Nat.add(Nt.Flat.size(k), s0), A.Els.len(ea)), +sh: A.Sh.fine(t), +fe: A.Els.fine(A.Sh.r(t), ea), +from: Af.Source(ds, t, b, y, a, ea),
  +steps: Sp.Le(Ac.Steps(max), p), +ft: {Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool}, +hd: Heads(s, Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b), +some: {Nt.Exp.test.run(Nt.Test.none{}, Some{v}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>},
  +ev: {v == Nt.Wd.ptr{Nt.Cell.ctor{kk, rv}, True{}, av, uv} : Nt.Wd}, +ins: Ash.Inside(s, Nt.Cell.ctor{kk, rv}, av), +sv: Ash.Shaped(s, v, Fw.Shape(p, v, s, fs)), kn: Ae.Known(Fw.is_in(A.Sh.r(t), Rt.Set.ks()))) ->
  An2.Made(v, ds, max, s, Set.run(1n+p, Nt.Wd.arr{a, s0, k, uw}, i, v, s, fs), k, An2.Act.put{i, A.Els.tree(t, k, s0, ea)}):
  match kn:
    case Inl{+e}:
      %Equal.sym(Nt.Wd, v, Nt.Wd.ptr{Nt.Cell.ctor{kk, rv}, True{}, av, uv}, ev) : An2.Made(_, ds, max, s, Set.run(1n+p, Nt.Wd.arr{a, s0, k, uw}, i, _, s, fs), k, An2.Act.put{i, A.Els.tree(t, k, s0, ea)})
      fw.width.made(p, a, s0, k, uw, i, kk, rv, av, uv, ds, t, b, y, ea, max, s, f, fs, found, hm, hf, hx, flat, deep, lt, le, sh, fe, from, steps, ft, (%ev : Heads(s, Nt.Wd.arr{a, s0, k, uw}, i, _, a, t, b); hd),
        (%ev : {Nt.Exp.test.run(Nt.Test.none{}, Some{_}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}; some), e, ins)
    case Inr{+e}:
      set.cases(p, a, s0, k, uw, i, v, ds, t, b, y, ea, max, s, f, fs, found, hm, hf, hx, flat, deep, lt, le, sh, fe, from, steps, ft, hd, some, sv,
        Inr{((%Equal.sym(Nt.Wd, v, Nt.Wd.ptr{Nt.Cell.ctor{kk, rv}, True{}, av, uv}, ev) : {Nt.Test.run(Nt.Test.ptr{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}),
          Inr{((%Equal.sym(Nt.Wd, v, Nt.Wd.ptr{Nt.Cell.ctor{kk, rv}, True{}, av, uv}, ev) : {Nt.Test.run(Nt.Test.is_ctor{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}), e)})})

def set.pick.cell(+p: Nat, +a: Nat, +s0: Nat, +k: Nat, +uw: Bool, +i: Nat, tc: Nt.Cell, +av: Nat, +uv: Bool, +v: Nt.Wd, +ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Set.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +deep: Sp.Le(k, Nt.Flat.depth()), +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +le: Sp.Le(Nat.add(Nt.Flat.size(k), s0), A.Els.len(ea)), +sh: A.Sh.fine(t), +fe: A.Els.fine(A.Sh.r(t), ea), +from: Af.Source(ds, t, b, y, a, ea),
  +steps: Sp.Le(Ac.Steps(max), p), +ft: {Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool}, +hd: Heads(s, Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b), +some: {Nt.Exp.test.run(Nt.Test.none{}, Some{v}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>},
  +ev: {v == Nt.Wd.ptr{tc, True{}, av, uv} : Nt.Wd}, +ins: Ash.Inside(s, tc, av), +sv: Ash.Shaped(s, v, Fw.Shape(p, v, s, fs))) ->
  An2.Made(v, ds, max, s, Set.run(1n+p, Nt.Wd.arr{a, s0, k, uw}, i, v, s, fs), k, An2.Act.put{i, A.Els.tree(t, k, s0, ea)}):
  match tc:
    case Nt.Cell.ctor{+kk, +rv}:
      set.pick.ctor(p, a, s0, k, uw, i, kk, rv, av, uv, v, ds, t, b, y, ea, max, s, f, fs, found, hm, hf, hx, flat, deep, lt, le, sh, fe, from, steps, ft, hd, some, ev, ins, sv, Ae.known(Fw.is_in(A.Sh.r(t), Rt.Set.ks())))
    case Nt.Cell.pair{+zz}:
      set.cases(p, a, s0, k, uw, i, v, ds, t, b, y, ea, max, s, f, fs, found, hm, hf, hx, flat, deep, lt, le, sh, fe, from, steps, ft, hd, some, sv,
        Inr{((%Equal.sym(Nt.Wd, v, Nt.Wd.ptr{Nt.Cell.pair{zz}, True{}, av, uv}, ev) : {Nt.Test.run(Nt.Test.ptr{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}),
          Inl{(%Equal.sym(Nt.Wd, v, Nt.Wd.ptr{Nt.Cell.pair{zz}, True{}, av, uv}, ev) : {Nt.Test.run(Nt.Test.is_ctor{}, _, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}; {==})})})
    case Nt.Cell.con{}:
      set.cases(p, a, s0, k, uw, i, v, ds, t, b, y, ea, max, s, f, fs, found, hm, hf, hx, flat, deep, lt, le, sh, fe, from, steps, ft, hd, some, sv,
        Inr{((%Equal.sym(Nt.Wd, v, Nt.Wd.ptr{Nt.Cell.con{}, True{}, av, uv}, ev) : {Nt.Test.run(Nt.Test.ptr{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}),
          Inl{(%Equal.sym(Nt.Wd, v, Nt.Wd.ptr{Nt.Cell.con{}, True{}, av, uv}, ev) : {Nt.Test.run(Nt.Test.is_ctor{}, _, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}; {==})})})
    case Nt.Cell.fun{}:
      set.cases(p, a, s0, k, uw, i, v, ds, t, b, y, ea, max, s, f, fs, found, hm, hf, hx, flat, deep, lt, le, sh, fe, from, steps, ft, hd, some, sv,
        Inr{((%Equal.sym(Nt.Wd, v, Nt.Wd.ptr{Nt.Cell.fun{}, True{}, av, uv}, ev) : {Nt.Test.run(Nt.Test.ptr{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}),
          Inl{(%Equal.sym(Nt.Wd, v, Nt.Wd.ptr{Nt.Cell.fun{}, True{}, av, uv}, ev) : {Nt.Test.run(Nt.Test.is_ctor{}, _, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}; {==})})})
    case Nt.Cell.exp{}:
      set.cases(p, a, s0, k, uw, i, v, ds, t, b, y, ea, max, s, f, fs, found, hm, hf, hx, flat, deep, lt, le, sh, fe, from, steps, ft, hd, some, sv,
        Inr{((%Equal.sym(Nt.Wd, v, Nt.Wd.ptr{Nt.Cell.exp{}, True{}, av, uv}, ev) : {Nt.Test.run(Nt.Test.ptr{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}),
          Inl{(%Equal.sym(Nt.Wd, v, Nt.Wd.ptr{Nt.Cell.exp{}, True{}, av, uv}, ev) : {Nt.Test.run(Nt.Test.is_ctor{}, _, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}; {==})})})
    case Nt.Cell.frame{}:
      set.cases(p, a, s0, k, uw, i, v, ds, t, b, y, ea, max, s, f, fs, found, hm, hf, hx, flat, deep, lt, le, sh, fe, from, steps, ft, hd, some, sv,
        Inr{((%Equal.sym(Nt.Wd, v, Nt.Wd.ptr{Nt.Cell.frame{}, True{}, av, uv}, ev) : {Nt.Test.run(Nt.Test.ptr{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}),
          Inl{(%Equal.sym(Nt.Wd, v, Nt.Wd.ptr{Nt.Cell.frame{}, True{}, av, uv}, ev) : {Nt.Test.run(Nt.Test.is_ctor{}, _, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}; {==})})})

def set.pick(+p: Nat, +a: Nat, +s0: Nat, +k: Nat, +uw: Bool, +i: Nat, +v: Nt.Wd, +ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Set.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +deep: Sp.Le(k, Nt.Flat.depth()), +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +le: Sp.Le(Nat.add(Nt.Flat.size(k), s0), A.Els.len(ea)), +sh: A.Sh.fine(t), +fe: A.Els.fine(A.Sh.r(t), ea), +from: Af.Source(ds, t, b, y, a, ea),
  +steps: Sp.Le(Ac.Steps(max), p), +ft: {Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool}, +hd: Heads(s, Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b), +some: {Nt.Exp.test.run(Nt.Test.none{}, Some{v}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>},
  +sv: Ash.Shaped(s, v, Fw.Shape(p, v, s, fs)), +known: Ash.Known(s, v)) ->
  An2.Made(v, ds, max, s, Set.run(1n+p, Nt.Wd.arr{a, s0, k, uw}, i, v, s, fs), k, An2.Act.put{i, A.Els.tree(t, k, s0, ea)}):
  match known:
    case Inl{+sc}:
      set.cases(p, a, s0, k, uw, i, v, ds, t, b, y, ea, max, s, f, fs, found, hm, hf, hx, flat, deep, lt, le, sh, fe, from, steps, ft, hd, some, sv, Inl{Ash.scalar.ptr(v, sc)})
    case Inr{Tuple{+tc, Tuple{+av, Tuple{+uv, Tuple{+ev, +ins}}}}}:
      set.pick.cell(p, a, s0, k, uw, i, tc, av, uv, v, ds, t, b, y, ea, max, s, f, fs, found, hm, hf, hx, flat, deep, lt, le, sh, fe, from, steps, ft, hd, some, ev, ins, sv)

def set.shaped(+p: Nat, +a: Nat, +s0: Nat, +k: Nat, +uw: Bool, +i: Nat, +v: Nt.Wd, +ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Set.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +good: Known(ds, t, k, i, s0, ea, b, y, a), +steps: Sp.Le(Ac.Steps(max), p), +word: Sp.And(A.Is(Nt.Flat.ws(f), a, A.Sh.wd(t, b)), Sp.And(Sp.Le(1n+a, A.Flat.end(f)), {Nt.Nat.fits(a) == True{} : Bool})), +some: {Nt.Exp.test.run(Nt.Test.none{}, Some{v}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, +h: Ash.Shaped(s, v, Ash.Shape.run(p, v, s, fs)), +known: Ash.Known(s, v)) ->
  An2.Made(v, ds, max, s, Set.run(1n+p, Nt.Wd.arr{a, s0, k, uw}, i, v, s, fs), k, An2.Act.put{i, A.Els.tree(t, k, s0, ea)}):
  (((+deep, (+lt, +le)), (+sh, (+fe, +from)))) = good
  (+iw, (+ia, fa0)) = word
  +end = A.Flat.end(f)
  +w = {Nt.Wd.arr{a, s0, k, uw} : Nt.Wd}
  +c = As.flat.cap(f, ds, max, hm, flat)
  +r = A.Sh.r(t)
  +fa = {fa0 : {Nt.Nat.fits(a) == True{} : Bool}}
  +ft = {Ac.sh.fits(t, sh) : {Nt.Nat.fits(r) == True{} : Bool}}
  +e1 = {adr.w(s, a, s0, k, uw, i, v, fa) : {Nt.State.exp(s, Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), [w, Nt.Wd.num{i}, v]) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}}
  +l3 = {[w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}] : List<&2, Nt.Wd>}
  +e2 = {Ao.fetch(s, f, Nt.State.exp(s, Rt.L(3n), l3), a, A.Sh.wd(t, b), hf, loc.exp(s, 3n, l3, Nt.Wd.adr{a}, {==}), ia, iw) : {Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, Rt.L(3n), l3)) == Some{A.Sh.wd(t, b)} : Maybe<&2, Nt.Wd>}}
  +e3 = width.exp(s, w, i, v, a, t, b, ft)
  +l5 = {[w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}, A.Sh.wd(t, b), Nt.Wd.num{r}] : List<&2, Nt.Wd>}
  +e4 = val.exp(s, l5, v, {==})
  +o = Set.run(1n+p, w, i, v, s, fs)
  set.pick(p, a, s0, k, uw, i, v, ds, t, b, y, ea, max, s, f, fs, found, hm, hf, hx, flat, deep, lt, le, sh, fe, from, steps, ft, (e1, (e2, (e3, e4))), some, h, known)

def set.sees(+p: Nat, +a: Nat, +s0: Nat, +k: Nat, +uw: Bool, +i: Nat, +v: Nt.Wd, +ds: List<&2, A.Blk>, +t: A.Sh, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Set.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +good: Set.good(t, k, i, s0, ea), +sees: A.Dir.sees(ds, a, t, ea), +steps: Sp.Le(Ac.Steps(max), p), +some: {Nt.Exp.test.run(Nt.Test.none{}, Some{v}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, +h: Ash.Shaped(s, v, Ash.Shape.run(p, v, s, fs)), +known: Ash.Known(s, v)) ->
  An2.Made(v, ds, max, s, Set.run(1n+p, Nt.Wd.arr{a, s0, k, uw}, i, v, s, fs), k, An2.Act.put{i, A.Els.tree(t, k, s0, ea)}):
  (+b, (+y, (+has, (+sh, +at)))) = sees
  +fi = {Ace.dir.fine(ds, Nt.Flat.ws(f), a, t, ea, Av.flat.dir(f, ds, max, flat), (b, (y, (has, (sh, at))))) : Sp.And(A.Sh.fine(t), A.Els.fine(A.Sh.r(t), ea))}
  +rd = {Ag.flat.reads(ds, f, max, As.flat.cap(f, ds, max, hm, flat), flat) : Ag.Reads(ds, f)}
  +mm = {Ag.reads.memory(ds, f, rd) : Al.Memory(ds, f)}
  +in = {Al.memory.in(ds, f, mm) : A.Dir.in(ds, Nt.Flat.ws(f))}
  +wd = {Ag.blk.word(y, ds, Nt.Flat.ws(f), in, a, t, b, ea, Ag.reads.linked(ds, f, b, y, rd, has), has, Al.dir.block(ds, Nt.Flat.ws(f), b, y, in, has), sh, at) : Ag.Word.at(ds, Nt.Flat.ws(f), a, A.Sh.wd(t, b))}
  set.shaped(p, a, s0, k, uw, i, v, ds, t, b, y, ea, max, s, f, fs, found, hm, hf, hx, flat, (good, (L.fst(A.Sh.fine(t), A.Els.fine(A.Sh.r(t), ea), fi), (L.snd(A.Sh.fine(t), A.Els.fine(A.Sh.r(t), ea), fi), (has, (sh, at))))), steps,
    (L.fst(A.Is(Nt.Flat.ws(f), a, A.Sh.wd(t, b)), Al.Held(ds, a, 1n), wd), (Al.held.in(ds, f, a, 1n, 1n+a, mm, L.snd(A.Is(Nt.Flat.ws(f), a, A.Sh.wd(t, b)), Al.Held(ds, a, 1n), wd), K.le.refl(1n+a)), Ag.top.fits(ds, f, a, A.Sh.wd(t, b), mm, wd))), some, h, known)

# LAW: an array with v in place of the element i. Or none: there is no memory for it, or v is no
# element of its shape. Arrays that were there stay
def set.run(q: Nat, +a: Nat, +s0: Nat, +k: Nat, +uw: Bool, +i: Nat, +v: Nt.Wd, +ds: List<&2, A.Blk>, +t: A.Sh, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Set.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +good: Set.good(t, k, i, s0, ea), +sees: A.Dir.sees(ds, a, t, ea), +known: Ash.Known(s, v), +steps: Sp.Le(1n+Ac.Steps(max), q)) ->
  An2.Made(v, ds, max, s, Set.run(q, Nt.Wd.arr{a, s0, k, uw}, i, v, s, fs), k, An2.Act.put{i, A.Els.tree(t, k, s0, ea)}):
  match q:
    case 0n:
      K.ff(An2.Made(v, ds, max, s, Set.run(0n, Nt.Wd.arr{a, s0, k, uw}, i, v, s, fs), k, An2.Act.put{i, A.Els.tree(t, k, s0, ea)}), steps)
    case 1n+(+p):
      set.sees(p, a, s0, k, uw, i, v, ds, t, ea, max, s, f, fs, found, hm, hf, hx, flat, good, sees, steps, known.some(s, v, known), Ash.shape.run(p, v, s, fs, set.shape(fs, found), L.lin([p], L.C{10n}, L.V{0n}, [L.F{L.C{12n}, L.V{0n}}], (An2.some.steps(max, p, f, ds, flat, steps), Unit{}), {==}), known), known)
