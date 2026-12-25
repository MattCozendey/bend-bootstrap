# arrays: Rt.array.set
# =====================

import Base
import ../../shared/wasm/kit.bend as K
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
import ../../shared/wasm/half.bend as H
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
    Hp.Ex(Nat, a => Hp.Ex(Nt.State, t => Hp.Ex(List<&2, A.Blk>, xs => Sp.And(D.Does(c, q, ls, s, fs, Nt.Res.ret{Nt.Wd.arr{a, 0n, k}, t}),
      Sp.And(As.Moves(s, t), Sp.And(A.Flat.is(Nt.State.flat(t), xs, max), Sp.And(A.Dir.after(ds, xs), A.Arr(xs, a, 0n, k, z)))))))))

def t.map(+c: Nt.Ins, +d: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +l2: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +k: Nat, +z: Sp.Tree, h: T(c, q, ls, s, fs, ds, max, k, z),
  g: @+r: Nt.Res -> D.Does(c, q, ls, s, fs, r) -> D.Does(d, q, l2, s, fs, r)) -> T(d, q, l2, s, fs, ds, max, k, z):
  match h:
    case Inl{Tuple{+t, Tuple{e, rest}}}:
      Inl{(t, (g(Nt.Res.ret{Nt.Wd.none{}, t}, e), rest))}
    case Inr{Tuple{+a, Tuple{+t, Tuple{+xs, Tuple{e, rest}}}}}:
      Inr{(a, (t, (xs, (g(Nt.Res.ret{Nt.Wd.arr{a, 0n, k}, t}, e), rest))))}

def t.of(+c: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +k: Nat, +z: Sp.Tree, +r: Nt.Res, h: Ad2.Tries(ds, max, s, r, k, z), g: @+x: Nt.Res -> {r == x : Nt.Res} -> D.Does(c, q, ls, s, fs, x)) -> T(c, q, ls, s, fs, ds, max, k, z):
  match h:
    case Inl{Tuple{+t, Tuple{e, rest}}}:
      Inl{(t, (g(Nt.Res.ret{Nt.Wd.none{}, t}, e), rest))}
    case Inr{Tuple{+a, Tuple{+t, Tuple{+xs, Tuple{e, rest}}}}}:
      Inr{(a, (t, (xs, (g(Nt.Res.ret{Nt.Wd.arr{a, 0n, k}, t}, e), rest))))}

def t.to(+c: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +k: Nat, +z: Sp.Tree, +r: Nt.Res, h: T(c, q, ls, s, fs, ds, max, k, z), g: @+x: Nt.Res -> D.Does(c, q, ls, s, fs, x) -> {r == x : Nt.Res}) -> Ad2.Tries(ds, max, s, r, k, z):
  match h:
    case Inl{Tuple{+t, Tuple{e, rest}}}:
      Inl{(t, (g(Nt.Res.ret{Nt.Wd.none{}, t}, e), rest))}
    case Inr{Tuple{+a, Tuple{+t, Tuple{+xs, Tuple{e, rest}}}}}:
      Inr{(a, (t, (xs, (g(Nt.Res.ret{Nt.Wd.arr{a, 0n, k}, t}, e), rest))))}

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

def set.head(+q: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res, found: Set.found(fs), e: {Nt.State.exp(s, Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), [w, Nt.Wd.num{i}, v]) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>},
  g: {Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, Rt.L(3n), [w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}])) == Some{A.Sh.wd(t, b)} : Maybe<&2, Nt.Wd>}, r: {Nt.State.exp(s, Rt.Shape.width(Rt.L(4n)), [w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}, A.Sh.wd(t, b)]) == Some{Nt.Wd.num{A.Sh.r(t)}} : Maybe<&2, Nt.Wd>},
  l: {Nt.State.exps(s, [Rt.L(2n)], [w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}, A.Sh.wd(t, b), Nt.Wd.num{A.Sh.r(t)}]) == Some{[v]} : Maybe<&2, List<&2, Nt.Wd>>}, x: {Ash.Shape.run(q, v, s, fs) == Nt.Res.ret{tw, s} : Nt.Res}, h: D.Does(Set.shaped(), q, Ls(w, i, v, a, t, b, tw, Nil{}), s, fs, o)) ->
  {Set.run(1n+q, w, i, v, s, fs) == o : Nt.Res}:
  D.fun.run(Rt.Fun.array.set(), q, [w, Nt.Wd.num{i}, v], s, fs, o, set.fun(fs, found), {==}, (Nt.Wd.adr{a}, (e, (A.Sh.wd(t, b), (g, (Nt.Wd.num{A.Sh.r(t)}, (r, ([v], (tw, (s, (l, (x, h))))))))))))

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
  {Nt.State.exp(u, Nt.Exp.op{Nt.Op.arr{}, Rt.Adr(0n, Rt.L(10n)), Rt.Block.count(Rt.L(0n))}, Con{w, ls}) == Some{Nt.Wd.arr{q, 0n, k}} : Maybe<&2, Nt.Wd>}:
  match u h cw:
    case Nt.State{+m1, +g1, +p1, +x1, +o1} +e1 +e2:
      +u1 = {Nt.State{m1, g1, p1, x1, o1} : Nt.State}
      Ao.op.at(Nt.Op.arr{}, Nt.State.exp(u1, Rt.Adr(0n, Rt.L(10n)), Con{w, ls}), Nt.State.exp(u1, Rt.Block.count(Rt.L(0n)), Con{w, ls}), Nt.Wd.adr{q}, Nt.Wd.num{Nt.Flat.size(k)}, Some{Nt.Wd.arr{q, 0n, k}}, e1, e2, An.whole(q, k, deep, f8))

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
    Lc(w, i, v, a, t, b, tw, n, c, [Nt.Wd.num{q}, Nt.Wd.adr{Ag.Place(A.Sh.r(t), i, b)}, Nt.Wd.num{0n}]), u4, fs, Nt.Res.ret{Nt.Wd.arr{q, 0n, k}, Mark(u6, b, q)}):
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
        (Nt.Wd.arr{q, 0n, k}, (ret.exp(u7, w, q, Con{Nt.Wd.num{i}, Con{v, Con{Nt.Wd.adr{a}, Con{A.Sh.wd(t, b), Con{Nt.Wd.num{r}, Con{tw, lr}}}}}}, k, deep, Ft.eight(q, end, cap, L.lin([r, q, end], L.P{L.C{1n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (hq, Unit{}), {==})), adr.loc(u7, 10n, q, l2, {==}, fq), cw(u7, Con{Nt.Wd.num{i}, Con{v, Con{Nt.Wd.adr{a}, Con{A.Sh.wd(t, b), Con{Nt.Wd.num{r}, Con{tw, lr}}}}}})), {==})))))))))))))))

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
  d: D.Does(Set.push(), q1, ls, s, fs, Nt.Res.ret{Nt.Wd.arr{q, 0n, k}, u}), mv: As.Moves(s, u), +stay: Ad.Stay(ds, xs), h: Av.Newest(xs, Nt.State.flat(u), max, b, Au.Pushed(t, k, es, us, q, i, w0, row))) -> T(Set.push(), q1, ls, s, fs, ds, max, k, Tree.push(t, k, i, es, row)):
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
    push.does(s, u0, u4, q1, w, i, v, a, t, b, tw, n, c, q, f0, fs, Nt.Res.ret{Nt.Wd.arr{q, 0n, k}, u7}, end, cap, {==}, {==}, e1, e2, e3, L.lin([r, x, end], L.V{1n}, L.V{2n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}], (e4, Unit{}), {==}), fa, i2, rl, rm, push.last(u4, u6, q1, w, i, v, a, t, b, tw, n, k, c, q, fs, end, cap, n4, n6, e1, e2, e3, deep, cw, rp)),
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

def t.copy(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ls: List<&2, Nt.Wd>, h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1)) -> T(Set.copy(), q1, Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, ls), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row})):
  (found, (hm, (hf, (hx, (flat, (good, (from, (steps, val)))))))) = h
  +w = {Nt.Wd.arr{a, s0, k} : Nt.Wd}
  t.of(Set.copy(), q1, Ls(w, i, v, a, t, b, tw, ls), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row}), Ac.Copy.run(q1, w, i, v, A.Sh.wd(t, b), s, fs),
    Ac.copy.run(q1, a, s0, k, i, v, Some{row}, t, b, y, ds, ea, max, s, f, fs, set.copies(fs, found), hm, hf, hx, flat, good, from, steps, val), +o => e => ([w, Nt.Wd.num{i}, v, A.Sh.wd(t, b)], (copy.args(s, w, i, v, a, t, b, tw, ls), e)))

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

def t.some.go(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ls: List<&2, Nt.Wd>, +cw: Cw(s, Nt.Wd.arr{a, s0, k}, Nt.Flat.size(k)), +h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1), d: Ae.Known(Nat.is_lt(64n, Nt.Flat.size(k)))) -> T(Set.some(), q1, Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, ls), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row})):
  match d:
    case Inl{+c}:
      +l = Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, ls)
      Inl{(s, (Inl{(yes(Nt.State.test(s, Nt.Test.lt{}, Rt.N(64n), Rt.Block.count(Rt.L(0n)), l), Nat.is_lt(64n, Nt.Flat.size(k)), True{}, small.test(s, s, Nt.Wd.arr{a, s0, k}, Nt.Flat.size(k), Con{Nt.Wd.num{i}, Con{v, Con{Nt.Wd.adr{a}, Con{A.Sh.wd(t, b), Con{Nt.Wd.num{A.Sh.r(t)}, Con{tw, ls}}}}}}, cw), c), Ar.ret.does(s, q1, Nt.Wd.none{}, l, fs))}, (As.moves.refl(s), facts.flat(q1, f, ds, max, a, s0, k, i, v, row, t, b, y, ea, tw, s, fs, h))))}
    case Inr{+c}:
      +l = Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, ls)
      t.map(Set.copy(), Set.some(), q1, l, l, s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row}), t.copy(q1, f, ds, max, a, s0, k, i, v, row, t, b, y, ea, tw, s, fs, ls, h),
        +o => g => Inr{(yes(Nt.State.test(s, Nt.Test.lt{}, Rt.N(64n), Rt.Block.count(Rt.L(0n)), l), Nat.is_lt(64n, Nt.Flat.size(k)), False{}, small.test(s, s, Nt.Wd.arr{a, s0, k}, Nt.Flat.size(k), Con{Nt.Wd.num{i}, Con{v, Con{Nt.Wd.adr{a}, Con{A.Sh.wd(t, b), Con{Nt.Wd.num{A.Sh.r(t)}, Con{tw, ls}}}}}}, cw), c), g)})

def t.some(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ls: List<&2, Nt.Wd>, +cw: Cw(s, Nt.Wd.arr{a, s0, k}, Nt.Flat.size(k)), +h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1)) -> T(Set.some(), q1, Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, ls), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row})):
  t.some.go(q1, f, ds, max, a, s0, k, i, v, row, t, b, y, ea, tw, s, fs, ls, cw, h, Ae.known(Nat.is_lt(64n, Nt.Flat.size(k))))

# The tests before the push
# -------------------------

def size.exp(u: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +ls: List<&2, Nt.Wd>, +fb: {Nt.Nat.fits(1n+b) == True{} : Bool}, +f0: {Nt.Nat.fits(b) == True{} : Bool}) -> {Nt.State.exp(u, Rt.Plus(Set.b(), Rt.N(1n)), Ls(w, i, v, a, t, b, tw, ls)) == Some{Nt.Wd.adr{1n+b}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.op.at(Nt.Op.plus{}, Nt.Op.run(Nt.Op.adr{}, A.Sh.wd(t, b), Nt.Wd.none{}), Some{Nt.Wd.num{1n}}, Nt.Wd.adr{b}, Nt.Wd.num{1n}, Some{Nt.Wd.adr{1n+b}}, Ag.sh.adr(t, b, f0), {==}, Ao.plus(b, 1n, 1n+b, {==}, fb))

def size.inj(+k: Nat, +j: Nat, +lk: Sp.Le(k, Nt.Flat.depth()), +lj: Sp.Le(j, Nt.Flat.depth()), e: {Nt.Flat.size(k) == Nt.Flat.size(j) : Nat}) -> {k == j : Nat}:
  K.some.inj(Nat, k, j, Equal.trans(Maybe<&2, Nat>, Some{k}, Nt.Flat.log(23n, Nt.Flat.size(k)), Some{j}, Equal.sym(Maybe<&2, Nat>, Nt.Flat.log(23n, Nt.Flat.size(k)), Some{k}, An.log.size(23n, k, lk)),
    (%Equal.sym(Nat, Nt.Flat.size(k), Nt.Flat.size(j), e) : {Nt.Flat.log(23n, _) == Some{j} : Maybe<&2, Nat>}; An.log.size(23n, j, lj))))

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
def t.push(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>,
  +h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1), +cw: Cw(s, Nt.Wd.arr{a, s0, k}, Nt.Flat.size(k)), +bl: Block.of(f, ds, t, b, j, es, us, a, ea), +ev: {A.Olds.top(us, 2n+b) == a : Nat}, +ek: {j == k : Nat}) -> T(Set.push(), q1, l8(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, j, us), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row})):
  (+found, (+hm, (+hf, (+hx, (+flat, (+good, (_, (+steps, (_, val0))))))))) = h
  (+has, (+at, (+dj, (+len, (_, (_, (_, ft0))))))) = bl
  +val = {val0 : Aw.Val(s, v, row)}
  +ft = {ft0 : {Nt.Nat.fits(A.Olds.top(us, 2n+b)) == True{} : Bool}}
  +w = {Nt.Wd.arr{a, s0, k} : Nt.Wd}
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

def t.whole(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>,
  +h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1), +cw: Cw(s, Nt.Wd.arr{a, s0, k}, Nt.Flat.size(k)), +bl: Block.of(f, ds, t, b, j, es, us, a, ea), +ev: {A.Olds.top(us, 2n+b) == a : Nat}, +dk: Sp.Le(k, Nt.Flat.depth()), +dj: Sp.Le(j, Nt.Flat.depth()), d: Ae.Known(Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j)))) -> T(Set.whole(), q1, l8(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, j, us), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row})):
  match d:
    case Inl{+c1}:
      +l = l8(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, j, us)
      t.map(Set.push(), Set.whole(), q1, l, l, s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row}), t.push(q1, f, ds, max, a, s0, k, i, v, row, t, b, y, ea, tw, s, fs, j, es, us, h, cw, bl, ev, size.inj(j, k, dj, dk, Equal.sym(Nat, Nt.Flat.size(k), Nt.Flat.size(j), K.eq.nat(Nt.Flat.size(k), Nt.Flat.size(j), c1)))),
        +o => g => Inl{(yes(Nt.State.test(s, Nt.Test.eq{}, Rt.Block.count(Rt.L(0n)), Rt.L(8n), l), Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j)), True{}, whole.test(s, s, Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, A.Olds.top(us, 2n+b), Nt.Flat.size(j), Nt.Flat.size(k), cw), c1), g)})
    case Inr{+c1}:
      +l = l8(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, j, us)
      t.map(Set.some(), Set.whole(), q1, l, l, s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row}), t.some(q1, f, ds, max, a, s0, k, i, v, row, t, b, y, ea, tw, s, fs, [Nt.Wd.num{A.Olds.top(us, 2n+b)}, Nt.Wd.num{Nt.Flat.size(j)}], cw, h),
        +o => g => Inr{(yes(Nt.State.test(s, Nt.Test.eq{}, Rt.Block.count(Rt.L(0n)), Rt.L(8n), l), Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j)), False{}, whole.test(s, s, Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, A.Olds.top(us, 2n+b), Nt.Flat.size(j), Nt.Flat.size(k), cw), c1), g)})

def t.newest(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>,
  +h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1), +cw: Cw(s, Nt.Wd.arr{a, s0, k}, Nt.Flat.size(k)), +bl: Block.of(f, ds, t, b, j, es, us, a, ea), +dk: Sp.Le(k, Nt.Flat.depth()), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), d: Ae.Known(Nat.is_eq(A.Olds.top(us, 2n+b), a))) -> T(Set.newest(), q1, Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, [Nt.Wd.num{A.Olds.top(us, 2n+b)}]), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row})):
  match bl d:
    case Tuple{+has, Tuple{+at, Tuple{+dj, Tuple{+len, Tuple{+top, Tuple{+size, Tuple{+hi, +ft}}}}}}} Inl{+c1}:
      +u = A.Olds.top(us, 2n+b)
      +n = Nt.Flat.size(j)
      +end = A.Flat.end(f)
      +w = {Nt.Wd.arr{a, s0, k} : Nt.Wd}
      +l = Ls(w, i, v, a, t, b, tw, [Nt.Wd.num{u}])
      +hf = {facts.eq(q1, f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, h) : {Nt.State.flat(s) == f : Nt.Wd}}
      t.map(Set.whole(), Set.newest(), q1, l8(w, i, v, a, t, b, tw, j, us), l, s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row}), t.whole(q1, f, ds, max, a, s0, k, i, v, row, t, b, y, ea, tw, s, fs, j, es, us, h, cw, (has, (at, (dj, (len, (top, (size, (hi, ft))))))), K.eq.nat(u, a, c1), dk, dj, Ae.known(Nat.is_eq(Nt.Flat.size(k), n))),
        +o => g => Inl{(yes(Nt.State.test(s, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(7n)), Rt.L(3n), l), Nat.is_eq(u, a), True{}, newest.test(s, w, i, v, a, t, b, tw, u, ft), c1), (Nt.Wd.num{n}, (Ao.fetch(s, f, Nt.State.exp(s, Rt.Plus(Set.b(), Rt.N(1n)), l), 1n+b, Nt.Wd.num{n}, hf, size.exp(s, w, i, v, a, t, b, tw, [Nt.Wd.num{u}], Ft.below(1n+b, end, c, L.lin([b, end], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (hi, Unit{}), {==})), Ft.below(b, end, c, L.lin([b, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (hi, Unit{}), {==}))), L.lin([b, end], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (hi, Unit{}), {==}), size), g)))})
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, ft0}}}}}}} Inr{+c1}:
      +ft = {ft0 : {Nt.Nat.fits(A.Olds.top(us, 2n+b)) == True{} : Bool}}
      +l = Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, [Nt.Wd.num{A.Olds.top(us, 2n+b)}])
      t.map(Set.some(), Set.newest(), q1, l, l, s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row}), t.some(q1, f, ds, max, a, s0, k, i, v, row, t, b, y, ea, tw, s, fs, [Nt.Wd.num{A.Olds.top(us, 2n+b)}], cw, h),
        +o => g => Inr{(yes(Nt.State.test(s, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(7n)), Rt.L(3n), l), Nat.is_eq(A.Olds.top(us, 2n+b), a), False{}, newest.test(s, Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, A.Olds.top(us, 2n+b), ft), c1), g)})

# The whole code
# --------------

def count.w(s: Nt.State, +a: Nat, +s0: Nat, +k: Nat, +deep: Sp.Le(k, Nt.Flat.depth())) -> Cw(s, Nt.Wd.arr{a, s0, k}, Nt.Flat.size(k)):
  match s:
    case Nt.State{_, _, _, _, _}:
      An.count(a, s0, k, Nt.Wd.none{}, Nt.Wd.none{}, deep)

def block.of(+f: Nt.Wd, +ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +a: Nat, +ea: List<&2, A.Row()>, +has: A.Dir.has(ds, b, A.Blk{t, j, es, us}), +at: {A.Vers.at(us, es, 2n+b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}, +rd: Ag.Reads(ds, f), h: Al.Block.is(A.Blk{t, j, es, us}, b, Nt.Flat.ws(f), A.Flat.end(f))) -> Block.of(f, ds, t, b, j, es, us, a, ea):
  ((((_, (dj, len)), _), (top, (size, _))), (_, hi0)) = h
  +hi = {hi0 : Sp.Le(Nat.add(A.Block.size(A.Sh.r(t), Nt.Flat.size(j)), b), A.Flat.end(f))}
  +x = {A.Blk{t, j, es, us} : A.Blk}
  +mm = {Ag.reads.memory(ds, f, rd) : Al.Memory(ds, f)}
  +in = {Al.memory.in(ds, f, mm) : A.Dir.in(ds, Nt.Flat.ws(f))}
  (has, (at, (dj, (len, (top, (size, (L.lin([Nat.mul(Nt.Flat.size(j), A.Sh.r(t)), b, A.Flat.end(f)], L.P{L.C{3n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (hi, Unit{}), {==}),
    Ag.top.fits(ds, f, A.Olds.top(us, 2n+b), A.Sh.wd(t, b), mm, Ag.blk.word(x, ds, Nt.Flat.ws(f), in, A.Olds.top(us, 2n+b), t, b, es, Ag.reads.linked(ds, f, b, x, rd, has), has, Al.dir.block(ds, Nt.Flat.ws(f), b, x, in, has), {==}, Ag.at.top(us, es, 2n+b))))))))))

def t.test(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>,
  +h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1), +bl: Block.of(f, ds, t, b, j, es, us, a, ea)) -> T(Set.test(), q1, Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, Nil{}), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row})):
  (_, (+hm, (+hf, (_, (+flat, (+good, _)))))) = h
  (_, (_, (_, (_, (+top, (_, (+hi, _))))))) = bl
  +u = A.Olds.top(us, 2n+b)
  +end = A.Flat.end(f)
  +c = As.flat.cap(f, ds, max, hm, flat)
  +dk = Ac.good.deep(t, k, i, s0, ea, Some{row}, good)
  +w = {Nt.Wd.arr{a, s0, k} : Nt.Wd}
  +l6 = Ls(w, i, v, a, t, b, tw, Nil{})
  t.map(Set.newest(), Set.test(), q1, Ls(w, i, v, a, t, b, tw, [Nt.Wd.num{u}]), l6, s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row}),
    t.newest(q1, f, ds, max, a, s0, k, i, v, row, t, b, y, ea, tw, s, fs, j, es, us, h, count.w(s, a, s0, k, dk), bl, dk, c, Ae.known(Nat.is_eq(u, a))),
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

def t.block(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1), +from: Af.Source(ds, t, b, y, a, ea)) -> T(Set.test(), q1, Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, Nil{}), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row})):
  match y from:
    case A.Blk{+u, +j, +es, +us} Tuple{+has, Tuple{+e0, +at}}:
      +e = {e0 : {u == t : A.Sh}}
      +x = {A.Blk{u, j, es, us} : A.Blk}
      +g = {(%Equal.sym(A.Sh, u, t, e) : Facts(f, ds, max, a, s0, k, i, v, row, _, b, x, ea, s, fs, q1); h) : Facts(f, ds, max, a, s0, k, i, v, row, u, b, x, ea, s, fs, q1)}
      +flat = {facts.mem(q1, f, ds, max, a, s0, k, i, v, row, t, b, x, ea, s, fs, h) : A.Flat.is(f, ds, max)}
      %e : T(Set.test(), q1, Ls(Nt.Wd.arr{a, s0, k}, i, v, a, _, b, tw, Nil{}), s, fs, ds, max, k, Ac.Copy.tree(_, k, i, s0, ea, Some{row}))
      t.test(q1, f, ds, max, a, s0, k, i, v, row, u, b, x, ea, tw, s, fs, j, es, us, g, block.of(f, ds, u, b, j, es, us, a, ea, has, at, Ag.flat.reads(ds, f, max, facts.cap(q1, f, ds, max, a, s0, k, i, v, row, t, b, x, ea, s, fs, h), flat), Ag.dir.is(ds, f, max, b, x, flat, has)))
    case A.Gap{_} Tuple{_, Tuple{_, at}}:
      K.none.some(List<&2, A.Row()>, T(Set.test(), q1, Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, Nil{}), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row})), ea, at)
    case A.Log{_, _} Tuple{_, Tuple{_, at}}:
      K.none.some(List<&2, A.Row()>, T(Set.test(), q1, Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, Nil{}), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row})), ea, at)

def adr.w(s: Nt.State, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, h: {Nt.Nat.fits(a) == True{} : Bool}) -> {Nt.State.exp(s, Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), [Nt.Wd.arr{a, s0, k}, Nt.Wd.num{i}, v]) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}:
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

def some.does(+q: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +u: A.Sh, +c: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res, g: D.Does(Set.alike(), q, Ls(w, i, v, a, t, b, A.Sh.wd(u, c), Nil{}), s, fs, o)) -> D.Does(Set.shaped(), q, Ls(w, i, v, a, t, b, A.Sh.wd(u, c), Nil{}), s, fs, o):
  Inr{(Ar.none.test(s, 6n, A.Sh.wd(u, c), False{}, Ls(w, i, v, a, t, b, A.Sh.wd(u, c), Nil{}), {==}, An2.sh.some(u, c)), g)}

# the result when the shapes are the same
def set.same(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +u: A.Sh, +c: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res, +h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1),
  goes: Ali.Goes(Set.test(), Set.alike(), q1, Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, A.Sh.wd(u, c), Nil{}), s, fs), g: @+x: Nt.Res -> D.Does(Set.shaped(), q1, Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, A.Sh.wd(u, c), Nil{}), s, fs, x) -> {o == x : Nt.Res}) -> Ad2.Tries(ds, max, s, o, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row})):
  +w = {Nt.Wd.arr{a, s0, k} : Nt.Wd}
  +l = Ls(w, i, v, a, t, b, A.Sh.wd(u, c), Nil{})
  t.to(Set.shaped(), q1, l, s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row}), o,
    t.map(Set.test(), Set.shaped(), q1, l, l, s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row}), t.block(q1, f, ds, max, a, s0, k, i, v, row, t, b, y, ea, A.Sh.wd(u, c), s, fs, h, facts.from(q1, f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, h)), +x => d => some.does(q1, w, i, v, a, t, b, u, c, s, fs, x, goes(x)(d))), g)

def row.sh(+t: A.Sh, +u: A.Sh, +row: List<&2, Nt.Wd>, e: {t == u : A.Sh}, h: A.Row.is(A.Sh.r(u), row)) -> A.Row.is(A.Sh.r(t), row):
  %Equal.sym(A.Sh, t, u, e) : A.Row.is(A.Sh.r(_), row)
  h

def tries.sh(+t: A.Sh, +u: A.Sh, +row: List<&2, Nt.Wd>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +o: Nt.Res, +k: Nat, +i: Nat, +z: Sp.Tree, e: {t == u : A.Sh}, h: Ad2.Tries(ds, max, s, o, k, At.Tree.put(k, i, A.Row.tree(t, row), z))) -> Ad2.Tries(ds, max, s, o, k, At.Tree.put(k, i, A.Row.tree(u, row), z)):
  %e : Ad2.Tries(ds, max, s, o, k, At.Tree.put(k, i, A.Row.tree(_, row), z))
  h

# the first steps, which give the address of w, its shape and the words of an element
def Heads(+s: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat) -> Data:
  Sp.And({Nt.State.exp(s, Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), [w, Nt.Wd.num{i}, v]) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>},
    Sp.And({Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, Rt.L(3n), [w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}])) == Some{A.Sh.wd(t, b)} : Maybe<&2, Nt.Wd>}, Sp.And({Nt.State.exp(s, Rt.Shape.width(Rt.L(4n)), [w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}, A.Sh.wd(t, b)]) == Some{Nt.Wd.num{A.Sh.r(t)}} : Maybe<&2, Nt.Wd>},
      {Nt.State.exps(s, [Rt.L(2n)], [w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}, A.Sh.wd(t, b), Nt.Wd.num{A.Sh.r(t)}]) == Some{[v]} : Maybe<&2, List<&2, Nt.Wd>>})))

def head.of(+q: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res, found: Set.found(fs), hd: Heads(s, w, i, v, a, t, b), e: {Ash.Shape.run(q, v, s, fs) == Nt.Res.ret{tw, s} : Nt.Res},
  d: D.Does(Set.shaped(), q, Ls(w, i, v, a, t, b, tw, Nil{}), s, fs, o)) -> {Set.run(1n+q, w, i, v, s, fs) == o : Nt.Res}:
  (e1, (e2, (e3, e4))) = hd
  set.head(q, w, i, v, a, t, b, tw, s, fs, o, found, e1, e2, e3, e4, e, d)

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
    case Nt.Wd.none{} Inr{Tuple{+t, Tuple{+a, Tuple{e, _}}}}:
      K.ff({Nt.Exp.test.run(Nt.Test.none{}, Some{Nt.Wd.none{}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, (%Equal.sym(Nt.Wd, Nt.Wd.none{}, Nt.Wd.ptr{t, True{}, a}, e) : {False{} == Is.none(_) : Bool}; {==}))
    case Nt.Wd.ptr{_, _, _} _:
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
    case Nt.Wd.hdr{+n, +f} Inr{Tuple{+t, Tuple{+a, Tuple{e, _}}}}:
      K.ff({Nt.Exp.test.run(Nt.Test.none{}, Some{Nt.Wd.hdr{n, f}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, (%Equal.sym(Nt.Wd, Nt.Wd.hdr{n, f}, Nt.Wd.ptr{t, True{}, a}, e) : {False{} == Is.none(_) : Bool}; {==}))
    case Nt.Wd.fwd{+n} Inl{e}:
      K.ff({Nt.Exp.test.run(Nt.Test.none{}, Some{Nt.Wd.fwd{n}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, e)
    case Nt.Wd.fwd{+n} Inr{Tuple{+t, Tuple{+a, Tuple{e, _}}}}:
      K.ff({Nt.Exp.test.run(Nt.Test.none{}, Some{Nt.Wd.fwd{n}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, (%Equal.sym(Nt.Wd, Nt.Wd.fwd{n}, Nt.Wd.ptr{t, True{}, a}, e) : {False{} == Is.none(_) : Bool}; {==}))
    case Nt.Wd.adr{+n} Inl{e}:
      K.ff({Nt.Exp.test.run(Nt.Test.none{}, Some{Nt.Wd.adr{n}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, e)
    case Nt.Wd.adr{+n} Inr{Tuple{+t, Tuple{+a, Tuple{e, _}}}}:
      K.ff({Nt.Exp.test.run(Nt.Test.none{}, Some{Nt.Wd.adr{n}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, (%Equal.sym(Nt.Wd, Nt.Wd.adr{n}, Nt.Wd.ptr{t, True{}, a}, e) : {False{} == Is.none(_) : Bool}; {==}))
    case Nt.Wd.num{+n} Inl{e}:
      K.ff({Nt.Exp.test.run(Nt.Test.none{}, Some{Nt.Wd.num{n}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, e)
    case Nt.Wd.num{+n} Inr{Tuple{+t, Tuple{+a, Tuple{e, _}}}}:
      K.ff({Nt.Exp.test.run(Nt.Test.none{}, Some{Nt.Wd.num{n}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, (%Equal.sym(Nt.Wd, Nt.Wd.num{n}, Nt.Wd.ptr{t, True{}, a}, e) : {False{} == Is.none(_) : Bool}; {==}))
    case Nt.Wd.arr{_, _, _} _:
      {==}
    case Nt.Wd.flat{+n, +m} Inl{e}:
      K.ff({Nt.Exp.test.run(Nt.Test.none{}, Some{Nt.Wd.flat{n, m}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, e)
    case Nt.Wd.flat{+n, +m} Inr{Tuple{+t, Tuple{+a, Tuple{e, _}}}}:
      K.ff({Nt.Exp.test.run(Nt.Test.none{}, Some{Nt.Wd.flat{n, m}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, (%Equal.sym(Nt.Wd, Nt.Wd.flat{n, m}, Nt.Wd.ptr{t, True{}, a}, e) : {False{} == Is.none(_) : Bool}; {==}))
    case Nt.Wd.slot{+n, +m} Inl{e}:
      K.ff({Nt.Exp.test.run(Nt.Test.none{}, Some{Nt.Wd.slot{n, m}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, e)
    case Nt.Wd.slot{+n, +m} Inr{Tuple{+t, Tuple{+a, Tuple{e, _}}}}:
      K.ff({Nt.Exp.test.run(Nt.Test.none{}, Some{Nt.Wd.slot{n, m}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, (%Equal.sym(Nt.Wd, Nt.Wd.slot{n, m}, Nt.Wd.ptr{t, True{}, a}, e) : {False{} == Is.none(_) : Bool}; {==}))
    case Nt.Wd.raw{+n} Inl{e}:
      K.ff({Nt.Exp.test.run(Nt.Test.none{}, Some{Nt.Wd.raw{n}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, e)
    case Nt.Wd.raw{+n} Inr{Tuple{+t, Tuple{+a, Tuple{e, _}}}}:
      K.ff({Nt.Exp.test.run(Nt.Test.none{}, Some{Nt.Wd.raw{n}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, (%Equal.sym(Nt.Wd, Nt.Wd.raw{n}, Nt.Wd.ptr{t, True{}, a}, e) : {False{} == Is.none(_) : Bool}; {==}))

def set.cases(+p: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Set.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +deep: Sp.Le(k, Nt.Flat.depth()), +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +le: Sp.Le(Nat.add(Nt.Flat.size(k), s0), A.Els.len(ea)), +sh: A.Sh.fine(t), +fe: A.Els.fine(A.Sh.r(t), ea), +from: Af.Source(ds, t, b, y, a, ea),
  +steps: Sp.Le(Ac.Steps(max), p), +ft: {Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool},
  +hd: Heads(s, Nt.Wd.arr{a, s0, k}, i, v, a, t, b),
  +some: {Nt.Exp.test.run(Nt.Test.none{}, Some{v}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, +h: Ash.Shaped(s, v, Ash.Shape.run(p, v, s, fs))) ->
  An2.Made(v, ds, max, s, Set.run(1n+p, Nt.Wd.arr{a, s0, k}, i, v, s, fs), k, An2.Act.put{i, A.Els.tree(t, k, s0, ea)}):
  match h:
    case Inl{e}:
      Inl{head.of(p, Nt.Wd.arr{a, s0, k}, i, v, a, t, b, Nt.Wd.none{}, s, fs, Nt.Res.ret{Nt.Wd.none{}, s}, found, hd, e, none.does(p, Nt.Wd.arr{a, s0, k}, i, v, a, t, b, s, fs))}
    case Inr{Tuple{+u, Tuple{+c, Tuple{+row, Tuple{+e, Tuple{+el, Tuple{+val, Tuple{+su, +sc}}}}}}}}:
      +w = {Nt.Wd.arr{a, s0, k} : Nt.Wd}
      +l = Ls(w, i, v, a, t, b, A.Sh.wd(u, c), Nil{})
      +o = Set.run(1n+p, w, i, v, s, fs)
      +z = A.Els.tree(t, k, s0, ea)
      Ali.alike.run(An2.Made(v, ds, max, s, o, k, An2.Act.put{i, z}), 4n, 6n, t, b, u, c, Set.test(), Rt.Ret(Nt.Wd.none{}), p, l, s, fs, {==}, {==}, ft, Ac.sh.fits(u, su),
        +eq => goes => Inr{(u, (row, ((el, sc), tries.sh(t, u, row, ds, max, s, o, k, i, z, eq, set.same(p, f, ds, max, a, s0, k, i, v, row, t, b, y, ea, u, c, s, fs, o,
          (found, (hm, (hf, (hx, (flat, ((deep, ((lt, row.sh(t, u, row, eq, sc)), (le, (sh, fe)))), (from, (steps, (some, val))))))))), goes, +x => d => head.of(p, w, i, v, a, t, b, A.Sh.wd(u, c), s, fs, x, found, hd, e, d))))))},
        goes => Inl{head.of(p, w, i, v, a, t, b, A.Sh.wd(u, c), s, fs, Nt.Res.ret{Nt.Wd.none{}, s}, found, hd, e, some.does(p, w, i, v, a, t, b, u, c, s, fs, Nt.Res.ret{Nt.Wd.none{}, s}, goes(Nt.Res.ret{Nt.Wd.none{}, s})(Ar.ret.does(s, p, Nt.Wd.none{}, l, fs))))})

def set.shaped(+p: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Set.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +good: Known(ds, t, k, i, s0, ea, b, y, a), +steps: Sp.Le(Ac.Steps(max), p), +word: Sp.And(A.Is(Nt.Flat.ws(f), a, A.Sh.wd(t, b)), Sp.And(Sp.Le(1n+a, A.Flat.end(f)), {Nt.Nat.fits(a) == True{} : Bool})), +some: {Nt.Exp.test.run(Nt.Test.none{}, Some{v}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, +h: Ash.Shaped(s, v, Ash.Shape.run(p, v, s, fs))) ->
  An2.Made(v, ds, max, s, Set.run(1n+p, Nt.Wd.arr{a, s0, k}, i, v, s, fs), k, An2.Act.put{i, A.Els.tree(t, k, s0, ea)}):
  (((+deep, (+lt, +le)), (+sh, (+fe, +from)))) = good
  (+iw, (+ia, fa0)) = word
  +end = A.Flat.end(f)
  +w = {Nt.Wd.arr{a, s0, k} : Nt.Wd}
  +c = As.flat.cap(f, ds, max, hm, flat)
  +r = A.Sh.r(t)
  +fa = {fa0 : {Nt.Nat.fits(a) == True{} : Bool}}
  +ft = {Ac.sh.fits(t, sh) : {Nt.Nat.fits(r) == True{} : Bool}}
  +e1 = {adr.w(s, a, s0, k, i, v, fa) : {Nt.State.exp(s, Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), [w, Nt.Wd.num{i}, v]) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}}
  +l3 = {[w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}] : List<&2, Nt.Wd>}
  +e2 = {Ao.fetch(s, f, Nt.State.exp(s, Rt.L(3n), l3), a, A.Sh.wd(t, b), hf, loc.exp(s, 3n, l3, Nt.Wd.adr{a}, {==}), ia, iw) : {Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, Rt.L(3n), l3)) == Some{A.Sh.wd(t, b)} : Maybe<&2, Nt.Wd>}}
  +e3 = width.exp(s, w, i, v, a, t, b, ft)
  +l5 = {[w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}, A.Sh.wd(t, b), Nt.Wd.num{r}] : List<&2, Nt.Wd>}
  +e4 = val.exp(s, l5, v, {==})
  +o = Set.run(1n+p, w, i, v, s, fs)
  set.cases(p, a, s0, k, i, v, ds, t, b, y, ea, max, s, f, fs, found, hm, hf, hx, flat, deep, lt, le, sh, fe, from, steps, ft, (e1, (e2, (e3, e4))), some, h)

def set.sees(+p: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +ds: List<&2, A.Blk>, +t: A.Sh, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Set.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +good: Set.good(t, k, i, s0, ea), +sees: A.Dir.sees(ds, a, t, ea), +steps: Sp.Le(Ac.Steps(max), p), +some: {Nt.Exp.test.run(Nt.Test.none{}, Some{v}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, +h: Ash.Shaped(s, v, Ash.Shape.run(p, v, s, fs))) ->
  An2.Made(v, ds, max, s, Set.run(1n+p, Nt.Wd.arr{a, s0, k}, i, v, s, fs), k, An2.Act.put{i, A.Els.tree(t, k, s0, ea)}):
  (+b, (+y, (+has, (+sh, +at)))) = sees
  +fi = {Ace.dir.fine(ds, Nt.Flat.ws(f), a, t, ea, Av.flat.dir(f, ds, max, flat), (b, (y, (has, (sh, at))))) : Sp.And(A.Sh.fine(t), A.Els.fine(A.Sh.r(t), ea))}
  +rd = {Ag.flat.reads(ds, f, max, As.flat.cap(f, ds, max, hm, flat), flat) : Ag.Reads(ds, f)}
  +mm = {Ag.reads.memory(ds, f, rd) : Al.Memory(ds, f)}
  +in = {Al.memory.in(ds, f, mm) : A.Dir.in(ds, Nt.Flat.ws(f))}
  +wd = {Ag.blk.word(y, ds, Nt.Flat.ws(f), in, a, t, b, ea, Ag.reads.linked(ds, f, b, y, rd, has), has, Al.dir.block(ds, Nt.Flat.ws(f), b, y, in, has), sh, at) : Ag.Word.at(ds, Nt.Flat.ws(f), a, A.Sh.wd(t, b))}
  set.shaped(p, a, s0, k, i, v, ds, t, b, y, ea, max, s, f, fs, found, hm, hf, hx, flat, (good, (L.fst(A.Sh.fine(t), A.Els.fine(A.Sh.r(t), ea), fi), (L.snd(A.Sh.fine(t), A.Els.fine(A.Sh.r(t), ea), fi), (has, (sh, at))))), steps,
    (L.fst(A.Is(Nt.Flat.ws(f), a, A.Sh.wd(t, b)), Al.Held(ds, a, 1n), wd), (Al.held.in(ds, f, a, 1n, 1n+a, mm, L.snd(A.Is(Nt.Flat.ws(f), a, A.Sh.wd(t, b)), Al.Held(ds, a, 1n), wd), K.le.refl(1n+a)), Ag.top.fits(ds, f, a, A.Sh.wd(t, b), mm, wd))), some, h)

# LAW: an array with v in place of the element i. Or none: there is no memory for it, or v is no
# element of its shape. Arrays that were there stay
def set.run(q: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +ds: List<&2, A.Blk>, +t: A.Sh, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Set.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +good: Set.good(t, k, i, s0, ea), +sees: A.Dir.sees(ds, a, t, ea), +known: Ash.Known(s, v), +steps: Sp.Le(1n+Ac.Steps(max), q)) ->
  An2.Made(v, ds, max, s, Set.run(q, Nt.Wd.arr{a, s0, k}, i, v, s, fs), k, An2.Act.put{i, A.Els.tree(t, k, s0, ea)}):
  match q:
    case 0n:
      K.ff(An2.Made(v, ds, max, s, Set.run(0n, Nt.Wd.arr{a, s0, k}, i, v, s, fs), k, An2.Act.put{i, A.Els.tree(t, k, s0, ea)}), steps)
    case 1n+(+p):
      set.sees(p, a, s0, k, i, v, ds, t, ea, max, s, f, fs, found, hm, hf, hx, flat, good, sees, steps, known.some(s, v, known), Ash.shape.run(p, v, s, fs, set.shape(fs, found), L.lin([p], L.C{10n}, L.V{0n}, [L.F{L.C{12n}, L.V{0n}}], (An2.some.steps(max, p, f, ds, flat, steps), Unit{}), {==}), known))
