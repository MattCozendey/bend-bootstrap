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
  Rt.Set.push(Set.b(), Rt.L(5n))

def Set.near() -> Nt.Ins:
  Rt.Lt(Rt.L(3n), Rt.Block.last(Set.b(), Rt.L(5n), Rt.L(8n)), Set.push(), Set.copy())

def Set.whole() -> Nt.Ins:
  Rt.Eq(Rt.Block.count(Rt.L(0n)), Rt.L(8n), Set.near(), Set.some())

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
  Sp.And(Set.code(fs), Sp.And(Ash.Shape.found(fs), Ac.Copy.found(fs)))

def set.fun(+fs: List<&2, Nt.Fun>, h: Set.found(fs)) -> Set.code(fs):
  (a, _) = h
  a

def set.shape(+fs: List<&2, Nt.Fun>, h: Set.found(fs)) -> Ash.Shape.found(fs):
  (_, (a, _)) = h
  a

def set.copies(+fs: List<&2, Nt.Fun>, h: Set.found(fs)) -> Ac.Copy.found(fs):
  (_, (_, a)) = h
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

def size.exp(u: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +ls: List<&2, Nt.Wd>, +fb: {Nt.Nat.fits(1n+b) == True{} : Bool}, +f0: {Nt.Nat.fits(b) == True{} : Bool}) -> {Nt.State.exp(u, Rt.Plus(Set.b(), Rt.N(1n)), Ls(w, i, v, a, t, b, tw, ls)) == Some{Nt.Wd.adr{1n+b}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.op.at(Nt.Op.plus{}, Nt.Op.run(Nt.Op.adr{}, A.Sh.wd(t, b), Nt.Wd.none{}), Some{Nt.Wd.num{1n}}, Nt.Wd.adr{b}, Nt.Wd.num{1n}, Some{Nt.Wd.adr{1n+b}}, Ag.sh.adr(t, b, f0), {==}, Ao.plus(b, 1n, 1n+b, {==}, fb))

def el.exp(u: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +ls: List<&2, Nt.Wd>, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +in: Sp.Le(Nat.add(A.Sh.r(t), Ag.Place(A.Sh.r(t), i, b)), end), +fb: {Nt.Nat.fits(b) == True{} : Bool}) ->
  {Nt.State.exp(u, Rt.Block.at(Set.b(), Rt.L(5n), Rt.L(1n)), Ls(w, i, v, a, t, b, tw, ls)) == Some{Nt.Wd.adr{Ag.Place(A.Sh.r(t), i, b)}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ag.place.exp(Nt.Op.run(Nt.Op.adr{}, A.Sh.wd(t, b), Nt.Wd.none{}), Some{Nt.Wd.num{A.Sh.r(t)}}, Some{Nt.Wd.num{i}}, A.Sh.r(t), b, i, Ag.sh.adr(t, b, fb), {==}, {==}, end, c, in)

# the next version
def next.exp(u: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +ls: List<&2, Nt.Wd>, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +in: Sp.Le(2n+Nat.add(A.Sh.r(t), a), end)) ->
  {Nt.State.exp(u, Rt.Plus(Rt.L(3n), Rt.Add(Rt.L(5n), Rt.N(2n))), Ls(w, i, v, a, t, b, tw, ls)) == Some{Nt.Wd.adr{2n+Nat.add(A.Sh.r(t), a)}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      +r = A.Sh.r(t)
      Ao.op.at(Nt.Op.plus{}, Some{Nt.Wd.adr{a}}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{r}, Nt.Wd.num{2n}), Nt.Wd.adr{a}, Nt.Wd.num{2n+r}, Some{Nt.Wd.adr{2n+Nat.add(r, a)}}, {==},
        Ao.add(r, 2n, 2n+r, {==}, Ft.below(2n+r, end, c, L.lin([r, a, end], L.P{L.C{2n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (in, Unit{}), {==}))), Ao.plus(a, 2n+r, 2n+Nat.add(r, a), {==}, Ft.below(2n+Nat.add(r, a), end, c, in)))

# the locals of the push: the element is at x, the new version at q
def Lp(+w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +n: Nat, +x: Nat, +q: Nat, rest: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  Ls(w, i, v, a, t, b, tw, Con{Nt.Wd.num{a}, Con{Nt.Wd.num{n}, Con{Nt.Wd.adr{x}, Con{Nt.Wd.adr{q}, rest}}}})

def q.exp(u: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +n: Nat, +x: Nat, +q: Nat, +ls: List<&2, Nt.Wd>, +fq: {Nt.Nat.fits(1n+q) == True{} : Bool}) -> {Nt.State.exp(u, Rt.Plus(Rt.L(10n), Rt.N(1n)), Lp(w, i, v, a, t, b, tw, n, x, q, ls)) == Some{Nt.Wd.adr{1n+q}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.plus(q, 1n, 1n+q, {==}, fq)

def num.exp(u: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +n: Nat, +x: Nat, +q: Nat, +ls: List<&2, Nt.Wd>, +fq: {Nt.Nat.fits(q) == True{} : Bool}) -> {Nt.State.exp(u, Rt.Num(Rt.L(10n)), Lp(w, i, v, a, t, b, tw, n, x, q, ls)) == Some{Nt.Wd.num{q}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.num.adr(q, fq)

def move.args(u: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +n: Nat, +x: Nat, +q: Nat, +ls: List<&2, Nt.Wd>, +fx: {Nt.Nat.fits(1n+x) == True{} : Bool}, +fq: {Nt.Nat.fits(2n+q) == True{} : Bool}) ->
  {Nt.State.exps(u, [Rt.Plus(Rt.L(9n), Rt.N(1n)), Rt.Plus(Rt.L(10n), Rt.N(2n)), Rt.N(0n), Rt.L(5n)], Lp(w, i, v, a, t, b, tw, n, x, q, ls)) == Some{[Nt.Wd.adr{1n+x}, Nt.Wd.adr{2n+q}, Nt.Wd.num{0n}, Nt.Wd.num{A.Sh.r(t)}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      +l = {[Nt.Wd.num{0n}, Nt.Wd.num{A.Sh.r(t)}] : List<&2, Nt.Wd>}
      +y = {Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{q}, Nt.Wd.num{2n}) : Maybe<&2, Nt.Wd>}
      Ao.cons(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{x}, Nt.Wd.num{1n}), Nt.Wd.adr{1n+x}, Nt.Wds.cons(y, Some{l}), Con{Nt.Wd.adr{2n+q}, l}, Ao.plus(x, 1n, 1n+x, {==}, fx), Ao.cons(y, Nt.Wd.adr{2n+q}, Some{l}, l, Ao.plus(q, 2n, 2n+q, {==}, fq), {==}))

def put.args(u: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +n: Nat, +x: Nat, +q: Nat, +ls: List<&2, Nt.Wd>, +fx: {Nt.Nat.fits(1n+x) == True{} : Bool}) ->
  {Nt.State.exps(u, [Rt.L(2n), Rt.Plus(Rt.L(9n), Rt.N(1n)), Rt.N(0n), Rt.L(5n)], Lp(w, i, v, a, t, b, tw, n, x, q, ls)) == Some{[v, Nt.Wd.adr{1n+x}, Nt.Wd.num{0n}, Nt.Wd.num{A.Sh.r(t)}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      +l = {[Nt.Wd.num{0n}, Nt.Wd.num{A.Sh.r(t)}] : List<&2, Nt.Wd>}
      +y = {Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{x}, Nt.Wd.num{1n}) : Maybe<&2, Nt.Wd>}
      Ao.cons(Some{v}, v, Nt.Wds.cons(y, Some{l}), Con{Nt.Wd.adr{1n+x}, l}, {==}, Ao.cons(y, Nt.Wd.adr{1n+x}, Some{l}, l, Ao.plus(x, 1n, 1n+x, {==}, fx), {==}))

def loc.exp(u: Nt.State, +j: Nat, +ls: List<&2, Nt.Wd>, +y: Nt.Wd, h: {Nt.Wds.get(ls, j) == Some{y} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(u, Rt.L(j), ls) == Some{y} : Maybe<&2, Nt.Wd>}:
  Ar.loc(u, j, ls, y, h)

def Cw(+s: Nt.State, +w: Nt.Wd, +n: Nat) -> Data:
  {Nt.State.exp(s, Rt.Block.count(Rt.L(0n)), [w]) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}

def cw.of(s: Nt.State, u: Nt.State, +w: Nt.Wd, +n: Nat, +ls: List<&2, Nt.Wd>, h: Cw(s, w, n)) -> {Nt.State.exp(u, Rt.Block.count(Rt.L(0n)), Con{w, ls}) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}:
  match s u:
    case Nt.State{_, _, _, _, _} Nt.State{_, _, _, _, _}:
      h

def ret.exp(s: Nt.State, u: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +n: Nat, +x: Nat, +q: Nat, +ls: List<&2, Nt.Wd>, +k: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +iq: Sp.Le(1n+q, end), +deep: Sp.Le(k, Nt.Flat.depth()), h: Cw(s, w, Nt.Flat.size(k))) ->
  {Nt.State.exp(u, Nt.Exp.op{Nt.Op.arr{}, Rt.L(10n), Rt.Block.count(Rt.L(0n))}, Lp(w, i, v, a, t, b, tw, n, x, q, ls)) == Some{Nt.Wd.arr{q, 0n, k}} : Maybe<&2, Nt.Wd>}:
  match s u:
    case Nt.State{+m1, +g1, +p1, +x1, +o1} Nt.State{+m2, +g2, +p2, +x2, +o2}:
      Ao.op.at(Nt.Op.arr{}, Some{Nt.Wd.adr{q}}, Nt.State.exp(Nt.State{m2, g2, p2, x2, o2}, Rt.Block.count(Rt.L(0n)), Lp(w, i, v, a, t, b, tw, n, x, q, ls)), Nt.Wd.adr{q}, Nt.Wd.num{Nt.Flat.size(k)}, Some{Nt.Wd.arr{q, 0n, k}}, {==}, h, An.whole(q, k, deep, Ft.eight(q, end, c, iq)))

# A new version in its block
# --------------------------

def G1(+f: Nt.Wd, +q: Nat, +t: A.Sh, +b: Nat) -> Nt.Wd:
  Ao.Wrote(f, q, A.Sh.wd(t, b))

def G2(+f: Nt.Wd, +q: Nat, +t: A.Sh, +b: Nat, +m: Nat) -> Nt.Wd:
  Ao.Wrote(G1(f, q, t, b), 1n+q, Nt.Wd.num{m})

def S2(+s: Nt.State, +f: Nt.Wd, +q: Nat, +t: A.Sh, +b: Nat, +m: Nat) -> Nt.State:
  Ao.With(Ao.With(s, G1(f, q, t, b)), G2(f, q, t, b, m))

# the number q at x
def Mark(+u: Nt.State, +x: Nat, +q: Nat) -> Nt.State:
  Ao.With(u, Ao.Wrote(Nt.State.flat(u), x, Nt.Wd.num{q}))

def flat.two(+s: Nt.State, +f: Nt.Wd, +g: Nt.Wd) -> {Nt.State.flat(Ao.With(Ao.With(s, f), g)) == g : Nt.Wd}:
  Ao.flat.with(Ao.With(s, f), g)

def push.does(+s: Nt.State, +q1: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +n: Nat, +m: Nat, +k: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +u3: Nt.State, +u5: Nt.State, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +ef: {end == A.Flat.end(f) : Nat}, +e3: {end == A.Flat.end(Nt.State.flat(u3)) : Nat}, +e5: {end == A.Flat.end(Nt.State.flat(u5)) : Nat}, +ix: Sp.Le(1n+Nat.add(A.Sh.r(t), Ag.Place(A.Sh.r(t), i, b)), end),
  +iq: Sp.Le(2n+Nat.add(A.Sh.r(t), 2n+Nat.add(A.Sh.r(t), a)), end), +ib: Sp.Le(1n+b, end), +deep: Sp.Le(k, Nt.Flat.depth()), +cw: Cw(s, w, Nt.Flat.size(k)), +im: A.Is(Nt.Flat.ws(f), Ag.Place(A.Sh.r(t), i, b), Nt.Wd.num{m}), +out: Sp.Le(1n+Ag.Place(A.Sh.r(t), i, b), 2n+Nat.add(A.Sh.r(t), a)),
  +rm: {Aw.Move.run(q1, 1n+Ag.Place(A.Sh.r(t), i, b), 4n+Nat.add(A.Sh.r(t), a), 0n, A.Sh.r(t), S2(s, f, 2n+Nat.add(A.Sh.r(t), a), t, b, m), fs) == Nt.Res.ret{Nt.Wd.num{0n}, u3} : Nt.Res},
  +rp: {Aw.Set.run(q1, v, 1n+Ag.Place(A.Sh.r(t), i, b), 0n, A.Sh.r(t), Mark(u3, Ag.Place(A.Sh.r(t), i, b), 2n+Nat.add(A.Sh.r(t), a)), fs) == Nt.Res.ret{Nt.Wd.num{0n}, u5} : Nt.Res}) ->
  D.Does(Set.push(), q1, Ls(w, i, v, a, t, b, tw, [Nt.Wd.num{a}, Nt.Wd.num{n}]), s, fs, Nt.Res.ret{Nt.Wd.arr{2n+Nat.add(A.Sh.r(t), a), 0n, k}, Mark(u5, b, 2n+Nat.add(A.Sh.r(t), a))}):
  +r = A.Sh.r(t)
  +x = Ag.Place(r, i, b)
  +q = {2n+Nat.add(r, a) : Nat}
  +qe = {L.lin([r, q, end], L.P{L.C{2n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (iq, Unit{}), {==}) : Sp.Le(2n+q, end)}
  +xe = {L.lin([r, x, end], L.P{L.C{1n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (ix, Unit{}), {==}) : Sp.Le(1n+x, end)}
  +q1e = {L.lin([q, end], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.V{0n}}, L.V{1n}}], (qe, Unit{}), {==}) : Sp.Le(1n+q, end)}
  +g1 = G1(f, q, t, b)
  +s1 = Ao.With(s, g1)
  +s2 = S2(s, f, q, t, b, m)
  +e1 = {Equal.trans(Nat, end, A.Flat.end(f), A.Flat.end(g1), ef, Aw.wrote.end(f, q, A.Sh.wd(t, b))) : {end == A.Flat.end(g1) : Nat}}
  +fb = Ft.below(b, end, c, L.lin([b, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], (ib, Unit{}), {==}))
  +fx = Ft.below(1n+x, end, c, xe)
  +fq = Ft.below(q, end, c, L.lin([q, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{2n}, L.V{0n}}, L.V{1n}}], (qe, Unit{}), {==}))
  +nq = {Nt.Wd.num{q} : Nt.Wd}
  +l0 = {[Nt.Wd.num{a}, Nt.Wd.num{n}] : List<&2, Nt.Wd>}
  +lx = {[Nt.Wd.num{a}, Nt.Wd.num{n}, Nt.Wd.adr{x}] : List<&2, Nt.Wd>}
  +l1 = Lp(w, i, v, a, t, b, tw, n, x, q, Nil{})
  +l2 = Lp(w, i, v, a, t, b, tw, n, x, q, [Nt.Wd.num{m}])
  +l3 = {[Nt.Wd.num{m}, Nt.Wd.num{0n}] : List<&2, Nt.Wd>}
  +l4 = {[Nt.Wd.num{m}, Nt.Wd.num{0n}, Nt.Wd.num{0n}] : List<&2, Nt.Wd>}
  (Nt.Wd.adr{x}, (el.exp(s, w, i, v, a, t, b, tw, l0, end, c, L.lin([Nat.add(r, x), end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], (ix, Unit{}), {==}), fb), (Nt.Wd.adr{q}, (next.exp(s, w, i, v, a, t, b, tw, lx, end, c, L.lin([q, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{2n}, L.V{0n}}, L.V{1n}}], (qe, Unit{}), {==})),
    (A.Sh.wd(t, b), (s1, (loc.exp(s, 4n, l1, A.Sh.wd(t, b), {==}), (Ao.store(s, f, Nt.State.exp(s, Rt.L(10n), l1), q, A.Sh.wd(t, b), hf, loc.exp(s, 10n, l1, Nt.Wd.adr{q}, {==}), (%ef : Sp.Le(1n+q, _); q1e)),
      (Nt.Wd.num{m}, (Ao.fetch(s1, g1, Nt.State.exp(s1, Rt.L(9n), l1), x, Nt.Wd.num{m}, Ao.flat.with(s, g1), loc.exp(s1, 9n, l1, Nt.Wd.adr{x}, {==}), (%e1 : Sp.Le(1n+x, _); xe),
          Am.is.out([Am.Put{q, A.Sh.wd(t, b)}], Nt.Flat.ws(f), x, 1n+x, x, Nt.Wd.num{m}, K.le.refl(x), K.le.refl(1n+x), (Inr{out}, Unit{}), im)),
        (Nt.Wd.num{m}, (s2, (loc.exp(s1, 11n, l2, Nt.Wd.num{m}, {==}), (Ao.store(s1, g1, Nt.State.exp(s1, Rt.Plus(Rt.L(10n), Rt.N(1n)), l2), 1n+q, Nt.Wd.num{m}, Ao.flat.with(s, g1), q.exp(s1, w, i, v, a, t, b, tw, n, x, q, [Nt.Wd.num{m}], Ft.below(1n+q, end, c, q1e)), (%e1 : Sp.Le(2n+q, _); qe)),
          ([Nt.Wd.adr{1n+x}, Nt.Wd.adr{2n+q}, Nt.Wd.num{0n}, Nt.Wd.num{r}], (Nt.Wd.num{0n}, (u3, (move.args(s2, w, i, v, a, t, b, tw, n, x, q, [Nt.Wd.num{m}], fx, Ft.below(2n+q, end, c, qe)), (rm,
            (nq, (Mark(u3, x, q), (num.exp(u3, w, i, v, a, t, b, tw, n, x, q, l3, fq), (Ao.store(u3, Nt.State.flat(u3), Nt.State.exp(u3, Rt.L(9n), Lp(w, i, v, a, t, b, tw, n, x, q, l3)), x, nq, {==}, loc.exp(u3, 9n, Lp(w, i, v, a, t, b, tw, n, x, q, l3), Nt.Wd.adr{x}, {==}), (%e3 : Sp.Le(1n+x, _); xe)),
              ([v, Nt.Wd.adr{1n+x}, Nt.Wd.num{0n}, Nt.Wd.num{r}], (Nt.Wd.num{0n}, (u5, (put.args(Mark(u3, x, q), w, i, v, a, t, b, tw, n, x, q, l3, fx), (rp,
                (nq, (Mark(u5, b, q), (num.exp(u5, w, i, v, a, t, b, tw, n, x, q, l4, fq), (Ao.store(u5, Nt.State.flat(u5), Nt.State.exp(u5, Set.b(), Lp(w, i, v, a, t, b, tw, n, x, q, l4)), b, nq, {==}, b.exp(u5, w, i, v, a, t, b, tw, [Nt.Wd.num{a}, Nt.Wd.num{n}, Nt.Wd.adr{x}, Nt.Wd.adr{q}, Nt.Wd.num{m}, Nt.Wd.num{0n}, Nt.Wd.num{0n}], fb), (%e5 : Sp.Le(1n+b, _); ib)),
                  (Nt.Wd.arr{q, 0n, k}, (ret.exp(s, Mark(u5, b, q), w, i, v, a, t, b, tw, n, x, q, l4, k, end, c, q1e, deep, cw), {==}))))))))))))))))))))))))))))))))))

# what the push does to the memory f: the block at b gets the version q, and the element i, which was w0, is row
def Pushes(+s: Nt.State, +f: Nt.Wd, +t: A.Sh, +b: Nat, +m: Nat, +w0: List<&2, Nt.Wd>, +i: Nat, +row: List<&2, Nt.Wd>, +q1: Nat, +ls: List<&2, Nt.Wd>, +fs: List<&2, Nt.Fun>, +k: Nat, +q: Nat) -> Data:
  Hp.Ex(Nt.State, u => Sp.And(D.Does(Set.push(), q1, ls, s, fs, Nt.Res.ret{Nt.Wd.arr{q, 0n, k}, u}), Sp.And(As.Moves(s, u),
    Sp.And({Nt.Flat.ws(Nt.State.flat(u)) == Au.Push(q, t, b, m, w0, i, row, Nt.Flat.ws(f)) : List<&2, Nt.Wd>}, {Nt.Flat.pages(Nt.State.flat(u)) == Nt.Flat.pages(f) : Nat}))))

def mark.flat(+u: Nt.State, +x: Nat, +q: Nat) -> {Nt.State.flat(Mark(u, x, q)) == Ao.Wrote(Nt.State.flat(u), x, Nt.Wd.num{q}) : Nt.Wd}:
  Ao.flat.with(u, Ao.Wrote(Nt.State.flat(u), x, Nt.Wd.num{q}))

def mark.ws(+u: Nt.State, +x: Nat, +q: Nat) -> {Nt.Flat.ws(Nt.State.flat(Mark(u, x, q))) == Nt.Flat.sets(Nt.Flat.ws(Nt.State.flat(u)), x, Nt.Wd.num{q}) : List<&2, Nt.Wd>}:
  Equal.cong(Nt.Wd, List<&2, Nt.Wd>, g => Nt.Flat.ws(g), Nt.State.flat(Mark(u, x, q)), Ao.Wrote(Nt.State.flat(u), x, Nt.Wd.num{q}), mark.flat(u, x, q))

def mark.pages(+u: Nt.State, +x: Nat, +q: Nat) -> {Nt.Flat.pages(Nt.State.flat(Mark(u, x, q))) == Nt.Flat.pages(Nt.State.flat(u)) : Nat}:
  Equal.cong(Nt.Wd, Nat, g => Nt.Flat.pages(g), Nt.State.flat(Mark(u, x, q)), Ao.Wrote(Nt.State.flat(u), x, Nt.Wd.num{q}), mark.flat(u, x, q))

def push.puts(+s: Nt.State, +q1: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +n: Nat, +m: Nat, +w0: List<&2, Nt.Wd>, +k: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +u3: Nt.State, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +ef: {end == A.Flat.end(f) : Nat}, +ix: Sp.Le(1n+Nat.add(A.Sh.r(t), Ag.Place(A.Sh.r(t), i, b)), end), +iq: Sp.Le(2n+Nat.add(A.Sh.r(t), 2n+Nat.add(A.Sh.r(t), a)), end), +ib: Sp.Le(1n+b, end), +deep: Sp.Le(k, Nt.Flat.depth()), +cw: Cw(s, w, Nt.Flat.size(k)),
  +im: A.Is(Nt.Flat.ws(f), Ag.Place(A.Sh.r(t), i, b), Nt.Wd.num{m}), +out: Sp.Le(1n+Ag.Place(A.Sh.r(t), i, b), 2n+Nat.add(A.Sh.r(t), a)),
  +rm: {Aw.Move.run(q1, 1n+Ag.Place(A.Sh.r(t), i, b), 4n+Nat.add(A.Sh.r(t), a), 0n, A.Sh.r(t), S2(s, f, 2n+Nat.add(A.Sh.r(t), a), t, b, m), fs) == Nt.Res.ret{Nt.Wd.num{0n}, u3} : Nt.Res}, +m3: As.Moves(S2(s, f, 2n+Nat.add(A.Sh.r(t), a), t, b, m), u3),
  +h3: Aw.Has(G2(f, 2n+Nat.add(A.Sh.r(t), a), t, b, m), Au.Row.puts(w0, 4n+Nat.add(A.Sh.r(t), a)), Nt.State.flat(u3)),
  +h: Aw.Did(Mark(u3, Ag.Place(A.Sh.r(t), i, b), 2n+Nat.add(A.Sh.r(t), a)), Nt.State.flat(Mark(u3, Ag.Place(A.Sh.r(t), i, b), 2n+Nat.add(A.Sh.r(t), a))), Au.Row.puts(row, 1n+Ag.Place(A.Sh.r(t), i, b)), Aw.Set.run(q1, v, 1n+Ag.Place(A.Sh.r(t), i, b), 0n, A.Sh.r(t), Mark(u3, Ag.Place(A.Sh.r(t), i, b), 2n+Nat.add(A.Sh.r(t), a)), fs))) ->
  Pushes(s, f, t, b, m, w0, i, row, q1, Ls(w, i, v, a, t, b, tw, [Nt.Wd.num{a}, Nt.Wd.num{n}]), fs, k, 2n+Nat.add(A.Sh.r(t), a)):
  (+ew3, +ep3) = h3
  (+u5, (+rp, (+m5, +h5))) = h
  +r = A.Sh.r(t)
  +x = Ag.Place(r, i, b)
  +q = {2n+Nat.add(r, a) : Nat}
  +g2 = G2(f, q, t, b, m)
  +s1 = Ao.With(s, G1(f, q, t, b))
  +s2 = S2(s, f, q, t, b, m)
  +u4 = Mark(u3, x, q)
  +g4 = Nt.State.flat(u4)
  +u6 = Mark(u5, b, q)
  +ps3 = {Au.Row.puts(w0, 2n+q) : List<&2, Am.Put>}
  +ps5 = {Au.Row.puts(row, 1n+x) : List<&2, Am.Put>}
  +e3 = {Equal.trans(Nat, end, A.Flat.end(f), A.Flat.end(Nt.State.flat(u3)), ef, Equal.sym(Nat, A.Flat.end(Nt.State.flat(u3)), A.Flat.end(f), Aw.end.pages(Nt.State.flat(u3), f, ep3))) : {end == A.Flat.end(Nt.State.flat(u3)) : Nat}}
  +ep5 = {L.snd({Nt.Flat.ws(Nt.State.flat(u5)) == Am.Puts(ps5, Nt.Flat.ws(g4)) : List<&2, Nt.Wd>}, {Nt.Flat.pages(Nt.State.flat(u5)) == Nt.Flat.pages(g4) : Nat}, h5) : {Nt.Flat.pages(Nt.State.flat(u5)) == Nt.Flat.pages(g4) : Nat}}
  +ew5 = {L.fst({Nt.Flat.ws(Nt.State.flat(u5)) == Am.Puts(ps5, Nt.Flat.ws(g4)) : List<&2, Nt.Wd>}, {Nt.Flat.pages(Nt.State.flat(u5)) == Nt.Flat.pages(g4) : Nat}, h5) : {Nt.Flat.ws(Nt.State.flat(u5)) == Am.Puts(ps5, Nt.Flat.ws(g4)) : List<&2, Nt.Wd>}}
  +p5 = {Equal.trans(Nat, Nt.Flat.pages(Nt.State.flat(u5)), Nt.Flat.pages(g4), Nt.Flat.pages(f), ep5, Equal.trans(Nat, Nt.Flat.pages(g4), Nt.Flat.pages(Nt.State.flat(u3)), Nt.Flat.pages(f), mark.pages(u3, x, q), ep3)) : {Nt.Flat.pages(Nt.State.flat(u5)) == Nt.Flat.pages(f) : Nat}}
  +e5 = {Equal.trans(Nat, end, A.Flat.end(f), A.Flat.end(Nt.State.flat(u5)), ef, Equal.sym(Nat, A.Flat.end(Nt.State.flat(u5)), A.Flat.end(f), Aw.end.pages(Nt.State.flat(u5), f, p5))) : {end == A.Flat.end(Nt.State.flat(u5)) : Nat}}
  +mk = {Nt.Wd.num{q} : Nt.Wd}
  (u6, (push.does(s, q1, w, i, v, a, t, b, tw, n, m, k, f, fs, u3, u5, end, c, hf, ef, e3, e5, ix, iq, ib, deep, cw, im, out, rm, rp),
    (As.moves.trans(s, s1, u6, As.moves.with(s, G1(f, q, t, b)), As.moves.trans(s1, s2, u6, As.moves.with(s1, g2), As.moves.trans(s2, u3, u6, m3, As.moves.trans(u3, u4, u6, As.moves.with(u3, Ao.Wrote(Nt.State.flat(u3), x, mk)), As.moves.trans(u4, u5, u6, m5, As.moves.with(u5, Ao.Wrote(Nt.State.flat(u5), b, mk))))))),
      ((%Equal.sym(List<&2, Nt.Wd>, Nt.Flat.ws(Nt.State.flat(u6)), Nt.Flat.sets(Nt.Flat.ws(Nt.State.flat(u5)), b, mk), mark.ws(u5, b, q)) : {_ == Au.Push(q, t, b, m, w0, i, row, Nt.Flat.ws(f)) : List<&2, Nt.Wd>};
        %Equal.sym(List<&2, Nt.Wd>, Nt.Flat.ws(Nt.State.flat(u5)), Am.Puts(ps5, Nt.Flat.ws(g4)), ew5) : {Nt.Flat.sets(_, b, mk) == Au.Push(q, t, b, m, w0, i, row, Nt.Flat.ws(f)) : List<&2, Nt.Wd>};
        %Equal.sym(List<&2, Nt.Wd>, Nt.Flat.ws(g4), Nt.Flat.sets(Nt.Flat.ws(Nt.State.flat(u3)), x, mk), mark.ws(u3, x, q)) : {Nt.Flat.sets(Am.Puts(ps5, _), b, mk) == Au.Push(q, t, b, m, w0, i, row, Nt.Flat.ws(f)) : List<&2, Nt.Wd>};
        %Equal.sym(List<&2, Nt.Wd>, Nt.Flat.ws(Nt.State.flat(u3)), Am.Puts(ps3, Nt.Flat.ws(g2)), ew3) : {Nt.Flat.sets(Am.Puts(ps5, Nt.Flat.sets(_, x, mk)), b, mk) == Au.Push(q, t, b, m, w0, i, row, Nt.Flat.ws(f)) : List<&2, Nt.Wd>}; {==}),
        Equal.trans(Nat, Nt.Flat.pages(Nt.State.flat(u6)), Nt.Flat.pages(Nt.State.flat(u5)), Nt.Flat.pages(f), mark.pages(u5, b, q), p5)))))

def push.goes(+s: Nt.State, +q1: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +n: Nat, +m: Nat, +w0: List<&2, Nt.Wd>, +k: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Set.found(fs), +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +ef: {end == A.Flat.end(f) : Nat}, +ix: Sp.Le(1n+Nat.add(A.Sh.r(t), Ag.Place(A.Sh.r(t), i, b)), end), +iq: Sp.Le(2n+Nat.add(A.Sh.r(t), 2n+Nat.add(A.Sh.r(t), a)), end), +ib: Sp.Le(1n+b, end), +deep: Sp.Le(k, Nt.Flat.depth()), +cw: Cw(s, w, Nt.Flat.size(k)),
  +im: A.Is(Nt.Flat.ws(f), Ag.Place(A.Sh.r(t), i, b), Nt.Wd.num{m}), +in: A.Row.in(w0, Nt.Flat.ws(f), 1n+Ag.Place(A.Sh.r(t), i, b)), +far: Sp.Le(1n+Nat.add(A.Sh.r(t), Ag.Place(A.Sh.r(t), i, b)), 2n+Nat.add(A.Sh.r(t), a)),
  +l0: {List.length(&2, Nt.Wd, w0) == A.Sh.r(t) : Nat}, +lr: {List.length(&2, Nt.Wd, row) == A.Sh.r(t) : Nat}, +val: Aw.Val(s, v, row), +steps: Sp.Le(1n+A.Sh.r(t), q1),
  +h: Aw.Did(S2(s, f, 2n+Nat.add(A.Sh.r(t), a), t, b, m), G2(f, 2n+Nat.add(A.Sh.r(t), a), t, b, m), Au.Row.puts(w0, 4n+Nat.add(A.Sh.r(t), a)), Aw.Move.run(q1, 1n+Ag.Place(A.Sh.r(t), i, b), 4n+Nat.add(A.Sh.r(t), a), 0n, A.Sh.r(t), S2(s, f, 2n+Nat.add(A.Sh.r(t), a), t, b, m), fs))) ->
  Pushes(s, f, t, b, m, w0, i, row, q1, Ls(w, i, v, a, t, b, tw, [Nt.Wd.num{a}, Nt.Wd.num{n}]), fs, k, 2n+Nat.add(A.Sh.r(t), a)):
  (+u3, (+rm, (+m3, +h3))) = h
  +r = A.Sh.r(t)
  +x = Ag.Place(r, i, b)
  +q = {2n+Nat.add(r, a) : Nat}
  +g2 = G2(f, q, t, b, m)
  +s1 = Ao.With(s, G1(f, q, t, b))
  +s2 = S2(s, f, q, t, b, m)
  +g3 = Nt.State.flat(u3)
  +g4 = Ao.Wrote(g3, x, Nt.Wd.num{q})
  +u4 = Mark(u3, x, q)
  +e4 = {Equal.trans(Nat, end, A.Flat.end(f), A.Flat.end(g4), ef, Equal.trans(Nat, A.Flat.end(f), A.Flat.end(g3), A.Flat.end(g4), Equal.sym(Nat, A.Flat.end(g3), A.Flat.end(f), Aw.has.end(g2, g3, Au.Row.puts(w0, 2n+q), h3)), Aw.wrote.end(g3, x, Nt.Wd.num{q}))) : {end == A.Flat.end(g4) : Nat}}
  +e5 = {(%Equal.sym(Nt.Wd, Nt.State.flat(u4), g4, mark.flat(u3, x, q)) : {end == A.Flat.end(_) : Nat}; e4) : {end == A.Flat.end(Nt.State.flat(u4)) : Nat}}
  +mv = {As.moves.trans(s, s1, u4, As.moves.with(s, G1(f, q, t, b)), As.moves.trans(s1, s2, u4, As.moves.with(s1, g2), As.moves.trans(s2, u3, u4, m3, As.moves.with(u3, g4)))) : As.Moves(s, u4)}
  push.puts(s, q1, w, i, v, row, a, t, b, tw, n, m, w0, k, f, fs, u3, end, c, hf, ef, ix, iq, ib, deep, cw, im, L.lin([r, x, q], L.P{L.C{1n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (far, Unit{}), {==}), rm, m3, h3,
    Aw.set.run(q1, v, row, 1n+x, r, u4, Nt.State.flat(u4), fs, Ac.copy.set(fs, set.copies(fs, found)), {==}, (%e5 : Ft.Cap(Sp.Pages.most(), _); c), lr, (%e5 : Sp.Le(Nat.add(r, 1n+x), _); L.lin([r, x, end], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (ix, Unit{}), {==})), steps, Aw.val.moves(s, u4, v, row, mv, val)))

def push.all(+s: Nt.State, +q1: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +n: Nat, +m: Nat, +w0: List<&2, Nt.Wd>, +k: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Set.found(fs), +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +ef: {end == A.Flat.end(f) : Nat}, +ix: Sp.Le(1n+Nat.add(A.Sh.r(t), Ag.Place(A.Sh.r(t), i, b)), end), +iq: Sp.Le(2n+Nat.add(A.Sh.r(t), 2n+Nat.add(A.Sh.r(t), a)), end), +ib: Sp.Le(1n+b, end), +deep: Sp.Le(k, Nt.Flat.depth()), +cw: Cw(s, w, Nt.Flat.size(k)),
  +im: A.Is(Nt.Flat.ws(f), Ag.Place(A.Sh.r(t), i, b), Nt.Wd.num{m}), +in: A.Row.in(w0, Nt.Flat.ws(f), 1n+Ag.Place(A.Sh.r(t), i, b)), +far: Sp.Le(1n+Nat.add(A.Sh.r(t), Ag.Place(A.Sh.r(t), i, b)), 2n+Nat.add(A.Sh.r(t), a)),
  +l0: {List.length(&2, Nt.Wd, w0) == A.Sh.r(t) : Nat}, +lr: {List.length(&2, Nt.Wd, row) == A.Sh.r(t) : Nat}, +val: Aw.Val(s, v, row), +steps: Sp.Le(1n+A.Sh.r(t), q1)) ->
  Pushes(s, f, t, b, m, w0, i, row, q1, Ls(w, i, v, a, t, b, tw, [Nt.Wd.num{a}, Nt.Wd.num{n}]), fs, k, 2n+Nat.add(A.Sh.r(t), a)):
  +r = A.Sh.r(t)
  +x = Ag.Place(r, i, b)
  +q = {2n+Nat.add(r, a) : Nat}
  +g1 = G1(f, q, t, b)
  +g2 = G2(f, q, t, b, m)
  +ps = {[Am.Put{q, A.Sh.wd(t, b)}, Am.Put{1n+q, Nt.Wd.num{m}}] : List<&2, Am.Put>}
  +e2 = {Equal.trans(Nat, end, A.Flat.end(f), A.Flat.end(g2), ef, Equal.trans(Nat, A.Flat.end(f), A.Flat.end(g1), A.Flat.end(g2), Aw.wrote.end(f, q, A.Sh.wd(t, b)), Aw.wrote.end(g1, 1n+q, Nt.Wd.num{m}))) : {end == A.Flat.end(g2) : Nat}}
  push.goes(s, q1, w, i, v, row, a, t, b, tw, n, m, w0, k, f, fs, found, end, c, hf, ef, ix, iq, ib, deep, cw, im, in, far, l0, lr, val, steps,
    Aw.move.run(q1, w0, 1n+x, 2n+q, 0n, r, S2(s, f, q, t, b, m), g2, fs, all.move(fs, Ac.copy.all(fs, set.copies(fs, found))), flat.two(s, g1, g2), (%e2 : Ft.Cap(Sp.Pages.most(), _); c), Equal.trans(Nat, Nat.add(List.length(&2, Nt.Wd, w0), 0n), List.length(&2, Nt.Wd, w0), r, K.add.zero(List.length(&2, Nt.Wd, w0)), l0),
      Inl{L.lin([r, x, q], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{2n}, L.V{2n}}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (far, Unit{}), {==})},
      (%e2 : Sp.Le(Nat.add(r, 1n+x), _); L.lin([r, x, q, end], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}, L.F{L.P{L.C{2n}, L.P{L.V{0n}, L.V{2n}}}, L.V{3n}}], (far, (iq, Unit{})), {==})), (%e2 : Sp.Le(Nat.add(r, 2n+q), _); L.lin([r, q, end], L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (iq, Unit{}), {==})),
      Am.row.stay(r, w0, ps, Nt.Flat.ws(f), 1n+x, q, 1n+x, K.le.refl(1n+x), L.lin([r, x, q], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (far, Unit{}), {==}), (Inr{K.le.refl(q)}, (Inr{L.le.up(1n, q)}, Unit{})), l0, in), (%Equal.sym(Nat, List.length(&2, Nt.Wd, w0), r, l0) : Sp.Le(1n+_, q1); steps)))

# Lists of writes
# ---------------

def Ps.app(xs: List<&2, Am.Put>, +ys: List<&2, Am.Put>) -> List<&2, Am.Put>:
  match xs:
    case Nil{}:
      ys
    case Con{x, rest}:
      Con{x, Ps.app(rest, ys)}

def puts.app(xs: List<&2, Am.Put>, +ys: List<&2, Am.Put>, +ws: List<&2, Nt.Wd>) -> {Am.Puts(Ps.app(xs, ys), ws) == Am.Puts(ys, Am.Puts(xs, ws)) : List<&2, Nt.Wd>}:
  match xs:
    case Nil{}:
      {==}
    case Con{Am.Put{+x, +w}, +rest}:
      puts.app(rest, ys, Nt.Flat.sets(ws, x, w))

def inside.app(xs: List<&2, Am.Put>, +ys: List<&2, Am.Put>, +lo: Nat, +hi: Nat, h: Au.Inside(xs, lo, hi), g: Au.Inside(ys, lo, hi)) -> Au.Inside(Ps.app(xs, ys), lo, hi):
  match xs h:
    case Nil{} _:
      g
    case Con{Am.Put{_, _}, +rest} Tuple{a, more}:
      (a, inside.app(rest, ys, lo, hi, more, g))

# all the writes of a push
def Ps(+q: Nat, +t: A.Sh, +b: Nat, +m: Nat, +w0: List<&2, Nt.Wd>, +i: Nat, +row: List<&2, Nt.Wd>) -> List<&2, Am.Put>:
  Ps.app(Au.News(q, t, b, m, w0), Ps.app(Au.Both(A.Sh.r(t), i, 2n+b, row, q), [Am.Put{b, Nt.Wd.num{q}}]))

def ps.puts(+q: Nat, +t: A.Sh, +b: Nat, +m: Nat, +w0: List<&2, Nt.Wd>, +i: Nat, +row: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>) -> {Am.Puts(Ps(q, t, b, m, w0, i, row), ws) == Au.Push(q, t, b, m, w0, i, row, ws) : List<&2, Nt.Wd>}:
  +p1 = Au.News(q, t, b, m, w0)
  +p2 = Au.Both(A.Sh.r(t), i, 2n+b, row, q)
  +p3 = {[Am.Put{b, Nt.Wd.num{q}}] : List<&2, Am.Put>}
  Equal.trans(List<&2, Nt.Wd>, Am.Puts(Ps.app(p1, Ps.app(p2, p3)), ws), Am.Puts(Ps.app(p2, p3), Am.Puts(p1, ws)), Am.Puts(p3, Am.Puts(p2, Am.Puts(p1, ws))), puts.app(p1, Ps.app(p2, p3), ws), puts.app(p2, p3, Am.Puts(p1, ws)))

# Where the versions are
# ----------------------

def Ver(+t: A.Sh, +k: Nat, +b: Nat, +us: List<&2, A.Old>) -> Nat:
  A.Olds.top(A.Sh.r(t), us, Ase.First(t, Nt.Flat.size(k), b))

def Next(+t: A.Sh, +k: Nat, +b: Nat, +us: List<&2, A.Old>) -> Nat:
  2n+Nat.add(A.Sh.r(t), Ver(t, k, b, us))

# a new version ends in its block
def ver.top(+t: A.Sh, +k: Nat, +b: Nat, +us: List<&2, A.Old>, +few: Sp.Le(1n+A.Olds.len(us), Nt.Flat.size(k))) -> Sp.Le(2n+Nat.add(A.Sh.r(t), Next(t, k, b, us)), Nat.add(Ase.Size(t, Nt.Flat.size(k)), b)):
  Am.olds.end(A.Sh.r(t), Con{A.Old{0n, 0n, Nil{}}, us}, Nt.Flat.size(k), b, few)

# an element ends before the next version
def ver.far(+t: A.Sh, +k: Nat, +b: Nat, +us: List<&2, A.Old>, +i: Nat, +lt: Sp.Le(1n+i, Nt.Flat.size(k))) -> Sp.Le(1n+Nat.add(A.Sh.r(t), Ag.Place(A.Sh.r(t), i, b)), Next(t, k, b, us)):
  +r = A.Sh.r(t)
  +p = Ase.First(t, Nt.Flat.size(k), b)
  +u = Ver(t, k, b, us)
  +e = {1n+Nat.add(r, Ag.Place(r, i, b)) : Nat}
  L.lin([e, p, u, r], L.V{0n}, L.P{L.C{2n}, L.P{L.V{3n}, L.V{2n}}}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{1n}, L.V{2n}}], (Au.place.end(r, i, Nt.Flat.size(k), b, lt), (Am.top.le(r, us, p), Unit{})), {==})

def inside(+t: A.Sh, +k: Nat, +b: Nat, +us: List<&2, A.Old>, +m: Nat, +w0: List<&2, Nt.Wd>, +i: Nat, +row: List<&2, Nt.Wd>, +l0: {List.length(&2, Nt.Wd, w0) == A.Sh.r(t) : Nat}, +lr: {List.length(&2, Nt.Wd, row) == A.Sh.r(t) : Nat}, +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +few: Sp.Le(1n+A.Olds.len(us), Nt.Flat.size(k))) ->
  Au.Inside(Ps(Next(t, k, b, us), t, b, m, w0, i, row), b, Nat.add(Ase.Size(t, Nt.Flat.size(k)), b)):
  +r = A.Sh.r(t)
  +n = Nt.Flat.size(k)
  +q = Next(t, k, b, us)
  +hi = {Nat.add(Ase.Size(t, n), b) : Nat}
  +x = Ag.Place(r, i, b)
  +top = {ver.top(t, k, b, us, few) : Sp.Le(2n+Nat.add(r, q), hi)}
  +far = {ver.far(t, k, b, us, i, lt) : Sp.Le(1n+Nat.add(r, x), q)}
  +bx = {L.lin([b, Nat.mul(i, 1n+r)], L.V{0n}, L.P{L.V{1n}, L.P{L.C{2n}, L.V{0n}}}, [], Unit{}, {==}) : Sp.Le(b, x)}
  +bq = {L.lin([b, x, r, q], L.V{0n}, L.V{3n}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.C{1n}, L.P{L.V{2n}, L.V{1n}}}, L.V{3n}}], (bx, (far, Unit{})), {==}) : Sp.Le(b, q)}
  inside.app(Au.News(q, t, b, m, w0), Ps.app(Au.Both(r, i, 2n+b, row, q), [Am.Put{b, Nt.Wd.num{q}}]), b, hi, Au.inside.up(Au.News(q, t, b, m, w0), q, 2n+Nat.add(r, q), b, hi, bq, top, Au.news.inside(r, q, t, b, m, w0, l0)),
    inside.app(Au.Both(r, i, 2n+b, row, q), [Am.Put{b, Nt.Wd.num{q}}], b, hi, Au.both.in(r, x, row, q, b, hi, lr, bx, L.lin([r, x, q, hi], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}, L.F{L.P{L.C{2n}, L.P{L.V{0n}, L.V{2n}}}, L.V{3n}}], (far, (top, Unit{})), {==})),
      ((K.le.refl(b), L.lin([b, q, r, hi], L.P{L.C{1n}, L.V{0n}}, L.V{3n}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.C{2n}, L.P{L.V{2n}, L.V{1n}}}, L.V{3n}}], (bq, (top, Unit{})), {==})), Unit{})))

def no.nil(ds: List<&2, A.Blk>, +b: Nat, +x: A.Blk, -T: Data, has: A.Dir.has(ds, b, x), e: {ds == Nil{} : List<&2, A.Blk>}) -> T:
  match ds has:
    case Nil{} h:
      Empty.absurd(T, h)
    case Con{+y, +rest} _:
      K.ff(T, Equal.cong(List<&2, A.Blk>, Bool, l => List.is_empty(&2, A.Blk, l), Con{y, rest}, Nil{}, e))

def word.zero(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +ps: List<&2, Am.Put>, +b: Nat, +x: A.Blk, +end: Nat, +o: Am.Out(ps, 0n, 1n), +has: A.Dir.has(ds, b, x), +e: {A.Dir.end(ds) == end : Nat},
  h: Sp.Alt(Sp.And(A.Is(ws, 0n, Nt.Wd.num{0n}), {ds == Nil{} : List<&2, A.Blk>}), A.Is(ws, 0n, Nt.Wd.num{A.Dir.end(ds)}))) -> A.Is(Am.Puts(ps, ws), 0n, Nt.Wd.num{end}):
  match h:
    case Inl{Tuple{_, g}}:
      no.nil(ds, b, x, A.Is(Am.Puts(ps, ws), 0n, Nt.Wd.num{end}), has, g)
    case Inr{i}:
      %e : A.Is(Am.Puts(ps, ws), 0n, Nt.Wd.num{_})
      Am.is.out(ps, ws, 0n, 1n, 0n, Nt.Wd.num{A.Dir.end(ds)}, {==}, {==}, o, i)

def holds.push(+f: Nt.Wd, +ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, +max: Nat, +ps: List<&2, Am.Put>, +b: Nat, +x: A.Blk, +hi: Nat, +low: Sp.Le(8n, b), +ins: Au.Inside(ps, b, hi), +has: A.Dir.has(ds, b, x), +af: A.Blks.after(ds, xs), in: A.Dir.in(xs, Am.Puts(ps, Nt.Flat.ws(f))),
  +e: {A.Dir.end(ds) == A.Dir.end(xs) : Nat}, h: A.Flat.is(f, ds, max)) -> Af.Holds(Am.Puts(ps, Nt.Flat.ws(f)), Nt.Flat.pages(f), xs, max):
  (_, ((w0, rest), (w1, (end, (one, le))))) = h
  +ws = Nt.Flat.ws(f)
  +o0 = {Au.out.below(ps, b, hi, 0n, 1n, K.le.trans(1n, 8n, b, {==}, low), ins) : Am.Out(ps, 0n, 1n)}
  +o1 = {Au.out.below(ps, b, hi, 1n, 2n, K.le.trans(2n, 8n, b, {==}, low), ins) : Am.Out(ps, 1n, 2n)}
  (in, ((Inr{word.zero(ds, ws, ps, b, x, A.Dir.end(xs), o0, has, e, w0)}, Af.rest.stay(ds, xs, ws, ps, Au.out.below(ps, b, hi, 0n, 8n, low, ins), +c => +n => h0 => Ad.blks.gap(ds, xs, c, n, af, h0), rest)), (Af.w.one(Nt.Flat.pages(f), A.Flat.end(f), ws, ps, o1, w1), ((%e : Sp.Le(_, A.Flat.end(f)); end), (one, le)))))

def flat.in(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, h: A.Flat.is(f, ds, max)) -> A.Dir.in(ds, Nt.Flat.ws(f)):
  (a, _) = h
  a

def push.dir(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +x: A.Blk, +y: A.Blk, +ps: List<&2, Am.Put>, +g: Nt.Wd, +hi: Nat, +ew: {Nt.Flat.ws(g) == Am.Puts(ps, Nt.Flat.ws(f)) : List<&2, Nt.Wd>}, +ep: {Nt.Flat.pages(g) == Nt.Flat.pages(f) : Nat},
  +low: Sp.Le(8n, b), +ins: Au.Inside(ps, b, hi), +has: A.Dir.has(ds, b, x), +h: A.Flat.is(f, ds, max), c: Ad.Changed(ds, Am.Puts(ps, Nt.Flat.ws(f)), b, y)) ->
  Hp.Ex(List<&2, A.Blk>, xs => Sp.And(A.Flat.is(g, xs, max), Sp.And(A.Dir.after(ds, xs), A.Dir.has(xs, b, y)))):
  (+xs, (in, (has2, af0))) = c
  +af = {af0 : A.Blks.after(ds, xs)}
  (xs, (Af.is.of(g, xs, max, Am.Puts(ps, Nt.Flat.ws(f)), Nt.Flat.pages(f), ew, ep, holds.push(f, ds, xs, max, ps, b, x, hi, low, ins, has, af, in, Ad.blks.end(ds, xs, af), h)), (Ad.after.blks(ds, xs, af), has2)))

def set.len(+r: Nat, +w: List<&2, Nt.Wd>, h: A.Row.is(r, w)) -> {List.length(&2, Nt.Wd, w) == r : Nat}:
  (a, _) = h
  a

def ds.in(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, h: A.Flat.is(f, ds, max)) -> A.Dir.in(ds, Nt.Flat.ws(f)):
  flat.in(f, ds, max, h)

# the memory after the push: the old arrays are there, and the new version at the head of its block
def push.flat(+f: Nt.Wd, +g: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +m: Nat, +w0: List<&2, Nt.Wd>, +i: Nat, +row: List<&2, Nt.Wd>, +rv: A.Row.is(A.Sh.r(t), row), +get: Al.Same(es, i, A.El{w0, m}),
  +few: Sp.Le(1n+A.Olds.len(us), Nt.Flat.size(k)), +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +has: A.Dir.has(ds, b, A.Blk{t, k, es, us}), +low: Sp.Le(8n, b), +fine: A.Blk.fine(A.Blk{t, k, es, us}, b), +fe: A.Els.fine(A.Sh.r(t), es), +fo: A.Olds.fine(A.Sh.r(t), us), +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat},
  +size: A.Is(Nt.Flat.ws(f), 1n+b, Nt.Wd.num{Nt.Flat.size(k)}), +els: A.Els.in(A.Sh.r(t), es, Nt.Flat.ws(f), 2n+b), +olds: A.Olds.in(t, us, Nt.Flat.ws(f), b, Ase.First(t, Nt.Flat.size(k), b)), +h: A.Flat.is(f, ds, max),
  +ew: {Nt.Flat.ws(g) == Au.Push(Next(t, k, b, us), t, b, m, w0, i, row, Nt.Flat.ws(f)) : List<&2, Nt.Wd>}, +ep: {Nt.Flat.pages(g) == Nt.Flat.pages(f) : Nat}) ->
  Hp.Ex(List<&2, A.Blk>, xs => Sp.And(A.Flat.is(g, xs, max), Sp.And(A.Dir.after(ds, xs), A.Dir.has(xs, b, Au.Pushed(t, k, es, us, Next(t, k, b, us), m, w0, i, row))))):
  +n = Nt.Flat.size(k)
  +r = A.Sh.r(t)
  +q = Next(t, k, b, us)
  +ps = Ps(q, t, b, m, w0, i, row)
  +ws = Nt.Flat.ws(f)
  +x = {A.Blk{t, k, es, us} : A.Blk}
  +y = Au.Pushed(t, k, es, us, q, m, w0, i, row)
  +hi = {Nat.add(Ase.Size(t, n), b) : Nat}
  +pe = {ps.puts(q, t, b, m, w0, i, row, ws) : {Am.Puts(ps, ws) == Au.Push(q, t, b, m, w0, i, row, ws) : List<&2, Nt.Wd>}}
  +rw = {Ae.fine.get(r, es, i, w0, m, fe, get) : A.Row.is(r, w0)}
  +ins = {inside(t, k, b, us, m, w0, i, row, set.len(r, w0, rw), set.len(r, row, rv), lt, few) : Au.Inside(ps, b, hi)}
  push.dir(f, ds, max, b, x, y, ps, g, hi, Equal.trans(List<&2, Nt.Wd>, Nt.Flat.ws(g), Au.Push(q, t, b, m, w0, i, row, ws), Am.Puts(ps, ws), ew, Equal.sym(List<&2, Nt.Wd>, Am.Puts(ps, ws), Au.Push(q, t, b, m, w0, i, row, ws), pe)), ep, low, ins, has, h,
    Ad.dir.push(ds, ws, ps, b, x, y, Ad.after.push(t, k, es, us, q, m, w0, i, row, get), ins, Ad.fine.push(t, k, es, us, b, q, {==}, m, w0, i, row, rv, get, few, fine),
      (%Equal.sym(List<&2, Nt.Wd>, Am.Puts(ps, ws), Au.Push(q, t, b, m, w0, i, row, ws), pe) : A.Blk.in(y, _, b); Au.push.in(t, b, n, es, us, m, w0, i, row, q, {==}, ws, len, lt, rv, rw, fe, fo, size, els, olds)), ds.in(f, ds, max, h), has))

def tree.push(+t: A.Sh, +k: Nat, +i: Nat, +es: List<&2, A.Row()>, +row: List<&2, Nt.Wd>, +q: Nat, +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat}) -> {Ac.Copy.tree(t, k, i, 0n, es, row) == A.Els.tree(t, k, 0n, A.Els.set(es, i, A.El{row, q})) : Sp.Tree}:
  +z = A.Row.tree(t, row)
  %K.add.zero(i) : {At.Tree.put(k, i, z, A.Els.tree(t, k, 0n, es)) == A.Els.tree(t, k, 0n, A.Els.set(es, _, A.El{row, q})) : Sp.Tree}
  Equal.sym(Sp.Tree, A.Els.tree(t, k, 0n, A.Els.set(es, Nat.add(i, 0n), A.El{row, q})), At.Tree.put(k, i, z, A.Els.tree(t, k, 0n, es)),
    At.tree.set(t, k, 0n, i, es, row, q, lt, (%Equal.sym(Nat, A.Els.len(es), Nt.Flat.size(k), len) : Sp.Le(1n+Nat.add(i, 0n), _); (%Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)) : Sp.Le(1n+_, Nt.Flat.size(k)); lt))))

def arr.push(+xs: List<&2, A.Blk>, +b: Nat, +t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +m: Nat, +w0: List<&2, Nt.Wd>, +i: Nat, +row: List<&2, Nt.Wd>, +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat},
  has: A.Dir.has(xs, b, Au.Pushed(t, k, es, us, Next(t, k, b, us), m, w0, i, row))) -> A.Arr(xs, Next(t, k, b, us), 0n, k, Ac.Copy.tree(t, k, i, 0n, es, row)):
  +q = Next(t, k, b, us)
  +n = Nt.Flat.size(k)
  +r = A.Sh.r(t)
  +y = {A.Els.set(es, i, A.El{row, q}) : List<&2, A.Row()>}
  +ly = {Equal.trans(Nat, A.Els.len(y), A.Els.len(es), n, Ae.len.set(es, i, A.El{row, q}), len) : {A.Els.len(y) == n : Nat}}
  (t, (y, ((b, (Au.Pushed(t, k, es, us, q, m, w0, i, row), (has, ({==}, (%Equal.sym(Bool, Nat.is_eq(q, q), True{}, K.eq.refl(q)) : {A.Pick(_, y, A.Vers.at(r, us, A.Els.undo(y, A.Old{i, m, w0}), Ase.First(t, n, b), q)) == Some{y} : Maybe<&2, List<&2, A.Row()>>}; {==}))))),
    ((%Equal.sym(Nat, A.Els.len(y), n, ly) : Sp.Le(Nat.add(n, 0n), _); L.le.eq(Nat.add(n, 0n), n, K.add.zero(n))), (An.at.zero(k), tree.push(t, k, i, es, row, q, lt, len))))))

# The push from the code
# ----------------------

def t.pushed(+q1: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +m: Nat, +w0: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +u: Nt.State,
  +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat}, d: D.Does(Set.push(), q1, Ls(w, i, v, Ver(t, k, b, us), t, b, tw, [Nt.Wd.num{Ver(t, k, b, us)}, Nt.Wd.num{Nt.Flat.size(k)}]), s, fs, Nt.Res.ret{Nt.Wd.arr{Next(t, k, b, us), 0n, k}, u}), mv: As.Moves(s, u),
  h: Hp.Ex(List<&2, A.Blk>, xs => Sp.And(A.Flat.is(Nt.State.flat(u), xs, max), Sp.And(A.Dir.after(ds, xs), A.Dir.has(xs, b, Au.Pushed(t, k, es, us, Next(t, k, b, us), m, w0, i, row)))))) ->
  T(Set.push(), q1, Ls(w, i, v, Ver(t, k, b, us), t, b, tw, [Nt.Wd.num{Ver(t, k, b, us)}, Nt.Wd.num{Nt.Flat.size(k)}]), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, 0n, es, row)):
  (+xs, (flat, (af, has))) = h
  Inr{(Next(t, k, b, us), (u, (xs, (d, (mv, (flat, (af, arr.push(xs, b, t, k, es, us, m, w0, i, row, lt, len, has))))))))}

def t.push(+q1: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +m: Nat, +w0: List<&2, Nt.Wd>, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat,
  +rv: A.Row.is(A.Sh.r(t), row), +get: Al.Same(es, i, A.El{w0, m}), +few: Sp.Le(1n+A.Olds.len(us), Nt.Flat.size(k)), +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +has: A.Dir.has(ds, b, A.Blk{t, k, es, us}), +low: Sp.Le(8n, b), +fine: A.Blk.fine(A.Blk{t, k, es, us}, b), +fe: A.Els.fine(A.Sh.r(t), es), +fo: A.Olds.fine(A.Sh.r(t), us), +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat},
  +size: A.Is(Nt.Flat.ws(f), 1n+b, Nt.Wd.num{Nt.Flat.size(k)}), +els: A.Els.in(A.Sh.r(t), es, Nt.Flat.ws(f), 2n+b), +olds: A.Olds.in(t, us, Nt.Flat.ws(f), b, Ase.First(t, Nt.Flat.size(k), b)), +h: A.Flat.is(f, ds, max), +p: Pushes(s, f, t, b, m, w0, i, row, q1, Ls(w, i, v, Ver(t, k, b, us), t, b, tw, [Nt.Wd.num{Ver(t, k, b, us)}, Nt.Wd.num{Nt.Flat.size(k)}]), fs, k, Next(t, k, b, us))) ->
  T(Set.push(), q1, Ls(w, i, v, Ver(t, k, b, us), t, b, tw, [Nt.Wd.num{Ver(t, k, b, us)}, Nt.Wd.num{Nt.Flat.size(k)}]), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, 0n, es, row)):
  (+u, (d, (mv, (+ew, +ep)))) = p
  t.pushed(q1, w, i, v, row, t, b, tw, k, es, us, m, w0, s, fs, ds, max, u, lt, len, d, mv, push.flat(f, Nt.State.flat(u), ds, max, b, t, k, es, us, m, w0, i, row, rv, get, few, lt, has, low, fine, fe, fo, len, size, els, olds, h, ew, ep))

# The copy from the code
# ----------------------

def Facts(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +q: Nat) -> Data:
  Sp.And(Set.found(fs), Sp.And(Sp.Le(max, U32.to_nat(Sp.Pages.most())), Sp.And({Nt.State.flat(s) == f : Nt.Wd}, Sp.And({Sp.State.max(s) == max : Nat}, Sp.And(A.Flat.is(f, ds, max), Sp.And(Ac.Copy.good(t, k, i, s0, ea, row), Sp.And(Af.Source(ds, t, b, y, a, ea), Sp.And(Sp.Le(Ac.Steps(max), q), Aw.Val(s, v, row)))))))))

def copy.args(u: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +ls: List<&2, Nt.Wd>) -> {Nt.State.exps(u, [Rt.L(0n), Rt.L(1n), Rt.L(2n), Rt.L(4n)], Ls(w, i, v, a, t, b, tw, ls)) == Some{[w, Nt.Wd.num{i}, v, A.Sh.wd(t, b)]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      {==}

def t.copy(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ls: List<&2, Nt.Wd>, h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1)) -> T(Set.copy(), q1, Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, ls), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, row)):
  (found, (hm, (hf, (hx, (flat, (good, (from, (steps, val)))))))) = h
  +w = {Nt.Wd.arr{a, s0, k} : Nt.Wd}
  t.of(Set.copy(), q1, Ls(w, i, v, a, t, b, tw, ls), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, row), Ac.Copy.run(q1, w, i, v, A.Sh.wd(t, b), s, fs),
    Ac.copy.run(q1, a, s0, k, i, v, row, t, b, y, ds, ea, max, s, f, fs, set.copies(fs, found), hm, hf, hx, flat, good, from, steps, val), +o => e => ([w, Nt.Wd.num{i}, v, A.Sh.wd(t, b)], (copy.args(s, w, i, v, a, t, b, tw, ls), e)))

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

def t.some.go(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ls: List<&2, Nt.Wd>, +cw: Cw(s, Nt.Wd.arr{a, s0, k}, Nt.Flat.size(k)), +h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1), d: Ae.Known(Nat.is_lt(64n, Nt.Flat.size(k)))) -> T(Set.some(), q1, Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, ls), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, row)):
  match d:
    case Inl{+c}:
      +l = Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, ls)
      Inl{(s, (Inl{(yes(Nt.State.test(s, Nt.Test.lt{}, Rt.N(64n), Rt.Block.count(Rt.L(0n)), l), Nat.is_lt(64n, Nt.Flat.size(k)), True{}, small.test(s, s, Nt.Wd.arr{a, s0, k}, Nt.Flat.size(k), Con{Nt.Wd.num{i}, Con{v, Con{Nt.Wd.adr{a}, Con{A.Sh.wd(t, b), Con{Nt.Wd.num{A.Sh.r(t)}, Con{tw, ls}}}}}}, cw), c), Ar.ret.does(s, q1, Nt.Wd.none{}, l, fs))}, (As.moves.refl(s), facts.flat(q1, f, ds, max, a, s0, k, i, v, row, t, b, y, ea, tw, s, fs, h))))}
    case Inr{+c}:
      +l = Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, ls)
      t.map(Set.copy(), Set.some(), q1, l, l, s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, row), t.copy(q1, f, ds, max, a, s0, k, i, v, row, t, b, y, ea, tw, s, fs, ls, h),
        +o => g => Inr{(yes(Nt.State.test(s, Nt.Test.lt{}, Rt.N(64n), Rt.Block.count(Rt.L(0n)), l), Nat.is_lt(64n, Nt.Flat.size(k)), False{}, small.test(s, s, Nt.Wd.arr{a, s0, k}, Nt.Flat.size(k), Con{Nt.Wd.num{i}, Con{v, Con{Nt.Wd.adr{a}, Con{A.Sh.wd(t, b), Con{Nt.Wd.num{A.Sh.r(t)}, Con{tw, ls}}}}}}, cw), c), g)})

def t.some(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ls: List<&2, Nt.Wd>, +cw: Cw(s, Nt.Wd.arr{a, s0, k}, Nt.Flat.size(k)), +h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1)) -> T(Set.some(), q1, Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, ls), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, row)):
  t.some.go(q1, f, ds, max, a, s0, k, i, v, row, t, b, y, ea, tw, s, fs, ls, cw, h, Ae.known(Nat.is_lt(64n, Nt.Flat.size(k))))

# The tests before the push
# -------------------------

# the last version of a block of n elements
def Last(+r: Nat, +n: Nat, +b: Nat) -> Nat:
  Nat.add(Nat.mul(n, 2n+r), A.Block.first(r, n, b))

def last.in(+r: Nat, +n: Nat, +b: Nat) -> Sp.Le(2n+Nat.add(r, Last(r, n, b)), Nat.add(A.Block.size(r, n), b)):
  +p = Nat.mul(n, 2n+r)
  +q = Nat.mul(n, 1n+r)
  L.lin([r, p, q, b], L.P{L.C{2n}, L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.C{2n}, L.V{3n}}}}}}, L.P{L.P{L.P{L.C{4n}, L.V{0n}}, L.P{L.V{1n}, L.V{2n}}}, L.V{3n}}, [], Unit{}, {==})

def vers.top(+r: Nat, us: List<&2, A.Old>, +es: List<&2, A.Row()>, +p: Nat, +a: Nat, +ea: List<&2, A.Row()>, +e: {A.Olds.top(r, us, p) == a : Nat}, +h: {A.Vers.at(r, us, es, p, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}) -> {es == ea : List<&2, A.Row()>}:
  match us e:
    case Nil{} +e1:
      Ae.pick.yes(Nat.is_eq(p, a), es, None{}, ea, (%e1 : {Nat.is_eq(p, _) == True{} : Bool}; K.eq.refl(p)), h)
    case Con{+u, +rest} +e1:
      +z = {2n+Nat.add(r, A.Olds.top(r, rest, p)) : Nat}
      Ae.pick.yes(Nat.is_eq(z, a), es, A.Vers.at(r, rest, A.Els.undo(es, u), p, a), ea, (%e1 : {Nat.is_eq(z, _) == True{} : Bool}; K.eq.refl(z)), h)

def size.inj(+k: Nat, +j: Nat, +lk: Sp.Le(k, Nt.Flat.depth()), +lj: Sp.Le(j, Nt.Flat.depth()), e: {Nt.Flat.size(k) == Nt.Flat.size(j) : Nat}) -> {k == j : Nat}:
  K.some.inj(Nat, k, j, Equal.trans(Maybe<&2, Nat>, Some{k}, Nt.Flat.log(23n, Nt.Flat.size(k)), Some{j}, Equal.sym(Maybe<&2, Nat>, Nt.Flat.log(23n, Nt.Flat.size(k)), Some{k}, An.log.size(23n, k, lk)),
    (%Equal.sym(Nat, Nt.Flat.size(k), Nt.Flat.size(j), e) : {Nt.Flat.log(23n, _) == Some{j} : Maybe<&2, Nat>}; An.log.size(23n, j, lj))))

def flat.end(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, h: A.Flat.is(f, ds, max)) -> Sp.Le(A.Dir.end(ds), A.Flat.end(f)):
  (_, (_, (_, (a, _)))) = h
  a

def fewer(+n: Nat, +u: Nat, +c: Nat, +h: Sp.Le(1n+Nat.mul(u, c), Nat.mul(n, c)), k: Sp.Alt(Sp.Le(n, u), Sp.Le(1n+u, n))) -> Sp.Le(1n+u, n):
  match k:
    case Inl{+l}:
      +x = Nat.mul(u, c)
      +z = Nat.mul(n, c)
      K.ff(Sp.Le(1n+u, n), L.lin([x, z], L.C{1n}, L.C{0n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.V{1n}, L.V{0n}}], (h, (Am.mul.le(n, u, c, l), Unit{})), {==}))
    case Inr{l}:
      l

def zero.of(+n: Nat, s: Nat, h: Sp.Le(Nat.add(n, s), n)) -> {0n == s : Nat}:
  match s:
    case 0n:
      {==}
    case 1n+(+p):
      K.ff({0n == 1n+p : Nat}, L.lin([n, p], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{0n}}], (h, Unit{}), {==}))

# a version before the last one has room for one more
def few.of(+t: A.Sh, +k: Nat, +b: Nat, +us: List<&2, A.Old>, h: Sp.Le(1n+Ver(t, k, b, us), Last(A.Sh.r(t), Nt.Flat.size(k), b))) -> Sp.Le(1n+A.Olds.len(us), Nt.Flat.size(k)):
  +n = Nt.Flat.size(k)
  +r = A.Sh.r(t)
  +p = Ase.First(t, n, b)
  +a = Ver(t, k, b, us)
  +u = A.Olds.len(us)
  +x = Nat.mul(u, 2n+r)
  +z = Nat.mul(n, 2n+r)
  +h0 = {L.le.eq(Nat.add(x, p), a, Equal.sym(Nat, a, Nat.add(x, p), Am.top.len(r, us, p))) : Sp.Le(Nat.add(x, p), a)}
  fewer(n, u, 2n+r, L.lin([x, z, p, a], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{1n}, L.V{3n}}, L.P{L.V{1n}, L.V{2n}}}, L.F{L.P{L.V{0n}, L.V{2n}}, L.V{3n}}], (h, (h0, Unit{})), {==}), M.le.or(n, u))

def good.row(+t: A.Sh, +k: Nat, +i: Nat, +s0: Nat, +ea: List<&2, A.Row()>, +w: List<&2, Nt.Wd>, h: Ac.Copy.good(t, k, i, s0, ea, w)) -> A.Row.is(A.Sh.r(t), w):
  (_, (_, (_, (_, (a, _))))) = h
  a

# the push when the array is the whole block
def t.near2(+q1: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +found: Set.found(fs), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +cw: Cw(s, w, Nt.Flat.size(k)), +rv: A.Row.is(A.Sh.r(t), row), +val: Aw.Val(s, v, row), +steps: Sp.Le(1n+A.Sh.r(t), q1), +few: Sp.Le(1n+A.Olds.len(us), Nt.Flat.size(k)), +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat}, +deep: Sp.Le(k, Nt.Flat.depth()),
  +flat: A.Flat.is(f, ds, max), +has: A.Dir.has(ds, b, A.Blk{t, k, es, us}), +hi: Sp.Le(Nat.add(Ase.Size(t, Nt.Flat.size(k)), b), A.Flat.end(f)), hb: Al.Block.is(A.Blk{t, k, es, us}, b, Nt.Flat.ws(f), A.Dir.end(ds)), +g: Hp.Ex(A.El, x => {A.Els.get(es, i) == Some{x} : Maybe<&2, A.Row()>})) ->
  T(Set.push(), q1, Ls(w, i, v, Ver(t, k, b, us), t, b, tw, [Nt.Wd.num{Ver(t, k, b, us)}, Nt.Wd.num{Nt.Flat.size(k)}]), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, 0n, es, row)):
  match hb g:
    case Tuple{Tuple{+fine0, Tuple{_, Tuple{size, Tuple{+els, olds}}}}, Tuple{low, _}} Tuple{A.El{+w0, +m}, +get0}:
      +r = A.Sh.r(t)
      +n = Nt.Flat.size(k)
      +end = A.Flat.end(f)
      +x = Ag.Place(r, i, b)
      +q = Next(t, k, b, us)
      +a = Ver(t, k, b, us)
      +get = {get0 : Al.Same(es, i, A.El{w0, m})}
      +fine = {fine0 : A.Blk.fine(A.Blk{t, k, es, us}, b)}
      +ff = {L.snd(A.Marks(r, us, es, Ase.First(t, n, b)), Sp.And(A.Els.fine(r, es), A.Olds.fine(r, us)), L.snd(A.Blk.fits(A.Blk{t, k, es, us}), Sp.And(A.Marks(r, us, es, Ase.First(t, n, b)), Sp.And(A.Els.fine(r, es), A.Olds.fine(r, us))), fine)) : Sp.And(A.Els.fine(r, es), A.Olds.fine(r, us))}
      +fe = {L.fst(A.Els.fine(r, es), A.Olds.fine(r, us), ff) : A.Els.fine(r, es)}
      +rw = {Ae.fine.get(r, es, i, w0, m, fe, get) : A.Row.is(r, w0)}
      +top = {K.le.trans(2n+Nat.add(r, q), Nat.add(Ase.Size(t, n), b), end, ver.top(t, k, b, us, few), hi) : Sp.Le(2n+Nat.add(r, q), end)}
      +far = {ver.far(t, k, b, us, i, lt) : Sp.Le(1n+Nat.add(r, x), q)}
      +at = Ae.els.at(r, es, Nt.Flat.ws(f), 2n+b, i, w0, m, els, get)
      t.push(q1, w, i, v, row, t, b, tw, k, es, us, m, w0, s, f, fs, ds, max, rv, get, few, lt, has, low, fine, fe, L.snd(A.Els.fine(r, es), A.Olds.fine(r, us), ff), len, size, els, olds, flat,
        push.all(s, q1, w, i, v, row, a, t, b, tw, n, m, w0, k, f, fs, found, end, c, hf, {==}, L.lin([Nat.add(r, x), q, r, end], L.P{L.C{1n}, L.V{0n}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.C{2n}, L.P{L.V{2n}, L.V{1n}}}, L.V{3n}}], (far, (top, Unit{})), {==}), top,
          L.lin([b, end, r, Nat.mul(i, 1n+r), q], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{1n}, L.P{L.V{2n}, L.P{L.V{3n}, L.P{L.C{2n}, L.V{0n}}}}}, L.V{4n}}, L.F{L.P{L.C{2n}, L.P{L.V{2n}, L.V{4n}}}, L.V{1n}}], (far, (top, Unit{})), {==}), deep, cw,
          L.fst(A.Is(Nt.Flat.ws(f), x, Nt.Wd.num{m}), A.Row.in(w0, Nt.Flat.ws(f), 1n+x), at), L.snd(A.Is(Nt.Flat.ws(f), x, Nt.Wd.num{m}), A.Row.in(w0, Nt.Flat.ws(f), 1n+x), at), far, set.len(r, w0, rw), set.len(r, row, rv), val, steps))

# the push when the version is the newest one of its block and the array is the whole block
def t.near(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>,
  +h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1), +cw: Cw(s, Nt.Wd.arr{a, s0, k}, Nt.Flat.size(k)), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +hi: Sp.Le(Nat.add(Ase.Size(t, Nt.Flat.size(j)), b), A.Flat.end(f)), +has: A.Dir.has(ds, b, A.Blk{t, j, es, us}), +at: {A.Vers.at(A.Sh.r(t), us, es, Ase.First(t, Nt.Flat.size(j), b), a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>},
  +hb: Al.Block.is(A.Blk{t, j, es, us}, b, Nt.Flat.ws(f), A.Dir.end(ds)), +deep: Sp.Le(j, Nt.Flat.depth()), +len: {A.Els.len(es) == Nt.Flat.size(j) : Nat}, +ev: {Ver(t, j, b, us) == a : Nat}, +ek: {j == k : Nat}, +ls: Sp.Le(1n+a, Last(A.Sh.r(t), Nt.Flat.size(j), b))) ->
  T(Set.push(), q1, Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, [Nt.Wd.num{Ver(t, j, b, us)}, Nt.Wd.num{Nt.Flat.size(j)}]), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, row)):
  (+found, (_, (+hf, (_, (+flat, (+good, (_, (+steps, +val)))))))) = h
  +w = {Nt.Wd.arr{a, s0, k} : Nt.Wd}
  +n = Nt.Flat.size(j)
  +p = Ase.First(t, n, b)
  +r = A.Sh.r(t)
  +ee = {vers.top(r, us, es, p, a, ea, ev, at) : {es == ea : List<&2, A.Row()>}}
  +kj = {Equal.sym(Nat, j, k, ek) : {k == j : Nat}}
  +lt = {(%kj : Sp.Le(1n+i, Nt.Flat.size(_)); Ac.good.lt(t, k, i, s0, ea, row, good)) : Sp.Le(1n+i, n)}
  +le = {(%kj : Sp.Le(Nat.add(Nt.Flat.size(_), s0), A.Els.len(ea)); Ac.good.le(t, k, i, s0, ea, row, good)) : Sp.Le(Nat.add(n, s0), A.Els.len(ea))}
  +e0 = {zero.of(n, s0, (%len : Sp.Le(Nat.add(n, s0), _); %Equal.sym(List<&2, A.Row()>, es, ea, ee) : Sp.Le(Nat.add(n, s0), A.Els.len(_)); le)) : {0n == s0 : Nat}}
  +cj = {(%kj : Cw(s, w, Nt.Flat.size(_)); cw) : Cw(s, w, n)}
  +ro = {good.row(t, k, i, s0, ea, row, good) : A.Row.is(r, row)}
  +rs = {L.snd(Sp.Le(1n, r), Sp.Le(r, 8n), Ad2.sh.most(t, Ac.good.sh(t, k, i, s0, ea, row, good))) : Sp.Le(r, 8n)}
  +st = {L.lin([r, q1], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.V{0n}, L.C{8n}}, L.F{L.C{12n}, L.V{1n}}], (rs, (An2.some.steps(max, q1, f, ds, flat, steps), Unit{})), {==}) : Sp.Le(1n+r, q1)}
  +l8 = {[Nt.Wd.num{Ver(t, j, b, us)}, Nt.Wd.num{Nt.Flat.size(j)}] : List<&2, Nt.Wd>}
  %ek : T(Set.push(), q1, Ls(w, i, v, a, t, b, tw, l8), s, fs, ds, max, _, Ac.Copy.tree(t, _, i, s0, ea, row))
  %e0 : T(Set.push(), q1, Ls(w, i, v, a, t, b, tw, l8), s, fs, ds, max, j, Ac.Copy.tree(t, j, i, _, ea, row))
  %ee : T(Set.push(), q1, Ls(w, i, v, a, t, b, tw, l8), s, fs, ds, max, j, Ac.Copy.tree(t, j, i, 0n, _, row))
  %ev : T(Set.push(), q1, Ls(w, i, v, _, t, b, tw, l8), s, fs, ds, max, j, Ac.Copy.tree(t, j, i, 0n, es, row))
  t.near2(q1, w, i, v, row, t, b, tw, j, es, us, s, f, fs, ds, max, found, c, hf, cj, ro, val, st, few.of(t, j, b, us, (%Equal.sym(Nat, Ver(t, j, b, us), a, ev) : Sp.Le(1n+_, Last(A.Sh.r(t), Nt.Flat.size(j), b)); ls)), lt, len, deep, flat, has, hi, hb, Ae.get.some(es, i, (%Equal.sym(Nat, A.Els.len(es), n, len) : Sp.Le(1n+i, _); lt)))

def last.test(u: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +m: Nat, +n: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +hi: Sp.Le(Nat.add(Ase.Size(t, n), b), end)) ->
  {Nt.State.test(u, Nt.Test.lt{}, Rt.L(3n), Rt.Block.last(Set.b(), Rt.L(5n), Rt.L(8n)), Ls(w, i, v, a, t, b, tw, [Nt.Wd.num{m}, Nt.Wd.num{n}])) == Some{Nat.is_lt(a, Last(A.Sh.r(t), n, b))} : Maybe<&2, Bool>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      +r = A.Sh.r(t)
      +y = Last(r, n, b)
      +x = Ag.Place(r, n, b)
      +z = Nat.mul(n, 2n+r)
      +g = Nat.mul(n, 1n+r)
      +le = {K.le.trans(2n+Nat.add(r, y), Nat.add(Ase.Size(t, n), b), end, last.in(r, n, b), hi) : Sp.Le(2n+Nat.add(r, y), end)}
      +vs = {[r, z, g, b, end] : List<&2, Nat>}
      +eb = {Nt.Op.run(Nt.Op.adr{}, A.Sh.wd(t, b), Nt.Wd.none{}) : Maybe<&2, Nt.Wd>}
      +ep = {Nt.Exp.op.run(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, eb, Some{Nt.Wd.num{2n}}), Nt.Exp.op.run(Nt.Op.mul{}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{r}, Nt.Wd.num{1n}), Some{Nt.Wd.num{n}})) : Maybe<&2, Nt.Wd>}
      +em = {Nt.Exp.op.run(Nt.Op.mul{}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{r}, Nt.Wd.num{2n}), Some{Nt.Wd.num{n}}) : Maybe<&2, Nt.Wd>}
      Ao.test.at(Nt.Test.lt{}, Some{Nt.Wd.adr{a}}, Nt.Exp.op.run(Nt.Op.plus{}, ep, em), Nt.Wd.adr{a}, Nt.Wd.adr{y}, Some{Nat.is_lt(a, y)}, {==},
        Ao.op.at(Nt.Op.plus{}, ep, em, Nt.Wd.adr{x}, Nt.Wd.num{z}, Some{Nt.Wd.adr{y}},
          Ag.place.exp(eb, Some{Nt.Wd.num{r}}, Some{Nt.Wd.num{n}}, r, b, n, Ag.sh.adr(t, b, Ft.below(b, end, c, L.lin(vs, L.V{3n}, L.V{4n}, [L.F{L.P{L.C{2n}, L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.C{2n}, L.V{3n}}}}}}, L.V{4n}}], (le, Unit{}), {==}))), {==}, {==}, end, c, L.lin(vs, L.P{L.V{0n}, L.P{L.V{2n}, L.P{L.C{2n}, L.V{3n}}}}, L.V{4n}, [L.F{L.P{L.C{2n}, L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.C{2n}, L.V{3n}}}}}}, L.V{4n}}], (le, Unit{}), {==})),
          Ao.op.at(Nt.Op.mul{}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{r}, Nt.Wd.num{2n}), Some{Nt.Wd.num{n}}, Nt.Wd.num{2n+r}, Nt.Wd.num{n}, Some{Nt.Wd.num{z}}, Ao.add(r, 2n, 2n+r, {==}, Ft.below(2n+r, end, c, L.lin(vs, L.P{L.C{2n}, L.V{0n}}, L.V{4n}, [L.F{L.P{L.C{2n}, L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.C{2n}, L.V{3n}}}}}}, L.V{4n}}], (le, Unit{}), {==}))), {==}, Ao.mul(2n+r, n, Ft.below(z, end, c, L.lin(vs, L.V{1n}, L.V{4n}, [L.F{L.P{L.C{2n}, L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.C{2n}, L.V{3n}}}}}}, L.V{4n}}], (le, Unit{}), {==})))),
          Ao.plus(x, z, y, {==}, Ft.below(y, end, c, L.lin(vs, L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.C{2n}, L.V{3n}}}}, L.V{4n}, [L.F{L.P{L.C{2n}, L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.C{2n}, L.V{3n}}}}}}, L.V{4n}}], (le, Unit{}), {==})))), {==})

def whole.test(s: Nt.State, u: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +m: Nat, +n: Nat, +z: Nat, h: Cw(s, w, z)) -> {Nt.State.test(u, Nt.Test.eq{}, Rt.Block.count(Rt.L(0n)), Rt.L(8n), Ls(w, i, v, a, t, b, tw, [Nt.Wd.num{m}, Nt.Wd.num{n}])) == Some{Nat.is_eq(z, n)} : Maybe<&2, Bool>}:
  match s u:
    case Nt.State{+m1, +g1, +p1, +x1, +o1} Nt.State{_, _, _, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Nt.State{m1, g1, p1, x1, o1}, Rt.Block.count(Rt.L(0n)), [w]), Some{Nt.Wd.num{z}}, h) : {Nt.Exp.test.run(Nt.Test.eq{}, _, Some{Nt.Wd.num{n}}) == Some{Nat.is_eq(z, n)} : Maybe<&2, Bool>}
      {==}

def newest.test(u: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +m: Nat, +fits: {Nt.Nat.fits(m) == True{} : Bool}) -> {Nt.State.test(u, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(7n)), Rt.L(3n), Ls(w, i, v, a, t, b, tw, [Nt.Wd.num{m}])) == Some{Nat.is_eq(m, a)} : Maybe<&2, Bool>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.test.at(Nt.Test.eq{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{m}), Some{Nt.Wd.adr{a}}, Nt.Wd.adr{m}, Nt.Wd.adr{a}, Some{Nat.is_eq(m, a)}, Ao.plus(0n, m, m, K.add.zero(m), fits), {==}, {==})

def t.last(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>,
  +h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1), +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +hi: Sp.Le(Nat.add(Ase.Size(t, Nt.Flat.size(j)), b), A.Flat.end(f)), near: Sp.Le(1n+a, Last(A.Sh.r(t), Nt.Flat.size(j), b)) -> T(Set.push(), q1, Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, [Nt.Wd.num{Ver(t, j, b, us)}, Nt.Wd.num{Nt.Flat.size(j)}]), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, row)), d: Ae.Known(Nat.is_lt(a, Last(A.Sh.r(t), Nt.Flat.size(j), b)))) -> T(Set.near(), q1, Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, [Nt.Wd.num{Ver(t, j, b, us)}, Nt.Wd.num{Nt.Flat.size(j)}]), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, row)):
  match d:
    case Inl{+c1}:
      +l = Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, [Nt.Wd.num{Ver(t, j, b, us)}, Nt.Wd.num{Nt.Flat.size(j)}])
      t.map(Set.push(), Set.near(), q1, Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, [Nt.Wd.num{Ver(t, j, b, us)}, Nt.Wd.num{Nt.Flat.size(j)}]), l, s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, row), near(K.lt.le(a, Last(A.Sh.r(t), Nt.Flat.size(j), b), c1)),
        +o => g => Inl{(yes(Nt.State.test(s, Nt.Test.lt{}, Rt.L(3n), Rt.Block.last(Set.b(), Rt.L(5n), Rt.L(8n)), l), Nat.is_lt(a, Last(A.Sh.r(t), Nt.Flat.size(j), b)), True{}, last.test(s, Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, Ver(t, j, b, us), Nt.Flat.size(j), A.Flat.end(f), cap, hi), c1), g)})
    case Inr{+c1}:
      +l = Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, [Nt.Wd.num{Ver(t, j, b, us)}, Nt.Wd.num{Nt.Flat.size(j)}])
      t.map(Set.copy(), Set.near(), q1, l, l, s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, row), t.copy(q1, f, ds, max, a, s0, k, i, v, row, t, b, y, ea, tw, s, fs, [Nt.Wd.num{Ver(t, j, b, us)}, Nt.Wd.num{Nt.Flat.size(j)}], h),
        +o => g => Inr{(yes(Nt.State.test(s, Nt.Test.lt{}, Rt.L(3n), Rt.Block.last(Set.b(), Rt.L(5n), Rt.L(8n)), l), Nat.is_lt(a, Last(A.Sh.r(t), Nt.Flat.size(j), b)), False{}, last.test(s, Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, Ver(t, j, b, us), Nt.Flat.size(j), A.Flat.end(f), cap, hi), c1), g)})

def t.whole(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>,
  +h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1), +cw: Cw(s, Nt.Wd.arr{a, s0, k}, Nt.Flat.size(k)), +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +hi: Sp.Le(Nat.add(Ase.Size(t, Nt.Flat.size(j)), b), A.Flat.end(f)), near: {Nt.Flat.size(k) == Nt.Flat.size(j) : Nat} -> Sp.Le(1n+a, Last(A.Sh.r(t), Nt.Flat.size(j), b)) -> T(Set.push(), q1, Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, [Nt.Wd.num{Ver(t, j, b, us)}, Nt.Wd.num{Nt.Flat.size(j)}]), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, row)), d: Ae.Known(Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j)))) -> T(Set.whole(), q1, Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, [Nt.Wd.num{Ver(t, j, b, us)}, Nt.Wd.num{Nt.Flat.size(j)}]), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, row)):
  match d:
    case Inl{+c1}:
      +l = Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, [Nt.Wd.num{Ver(t, j, b, us)}, Nt.Wd.num{Nt.Flat.size(j)}])
      t.map(Set.near(), Set.whole(), q1, Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, [Nt.Wd.num{Ver(t, j, b, us)}, Nt.Wd.num{Nt.Flat.size(j)}]), l, s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, row), t.last(q1, f, ds, max, a, s0, k, i, v, row, t, b, y, ea, tw, s, fs, j, es, us, h, cap, hi, near(K.eq.nat(Nt.Flat.size(k), Nt.Flat.size(j), c1)), Ae.known(Nat.is_lt(a, Last(A.Sh.r(t), Nt.Flat.size(j), b)))),
        +o => g => Inl{(yes(Nt.State.test(s, Nt.Test.eq{}, Rt.Block.count(Rt.L(0n)), Rt.L(8n), l), Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j)), True{}, whole.test(s, s, Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, Ver(t, j, b, us), Nt.Flat.size(j), Nt.Flat.size(k), cw), c1), g)})
    case Inr{+c1}:
      +l = Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, [Nt.Wd.num{Ver(t, j, b, us)}, Nt.Wd.num{Nt.Flat.size(j)}])
      t.map(Set.some(), Set.whole(), q1, l, l, s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, row), t.some(q1, f, ds, max, a, s0, k, i, v, row, t, b, y, ea, tw, s, fs, [Nt.Wd.num{Ver(t, j, b, us)}, Nt.Wd.num{Nt.Flat.size(j)}], cw, h),
        +o => g => Inr{(yes(Nt.State.test(s, Nt.Test.eq{}, Rt.Block.count(Rt.L(0n)), Rt.L(8n), l), Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j)), False{}, whole.test(s, s, Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, Ver(t, j, b, us), Nt.Flat.size(j), Nt.Flat.size(k), cw), c1), g)})

def t.newest(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>,
  +h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1), +cw: Cw(s, Nt.Wd.arr{a, s0, k}, Nt.Flat.size(k)), +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hi: Sp.Le(Nat.add(Ase.Size(t, Nt.Flat.size(j)), b), A.Flat.end(f)), +size: A.Is(Nt.Flat.ws(f), 1n+b, Nt.Wd.num{Nt.Flat.size(j)}), +ft: {Nt.Nat.fits(Ver(t, j, b, us)) == True{} : Bool},
  near: {Ver(t, j, b, us) == a : Nat} -> {Nt.Flat.size(k) == Nt.Flat.size(j) : Nat} -> Sp.Le(1n+a, Last(A.Sh.r(t), Nt.Flat.size(j), b)) -> T(Set.push(), q1, Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, [Nt.Wd.num{Ver(t, j, b, us)}, Nt.Wd.num{Nt.Flat.size(j)}]), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, row)), d: Ae.Known(Nat.is_eq(Ver(t, j, b, us), a))) -> T(Set.newest(), q1, Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, [Nt.Wd.num{Ver(t, j, b, us)}]), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, row)):
  match d:
    case Inl{+c1}:
      +l = Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, [Nt.Wd.num{Ver(t, j, b, us)}])
      +ib = {L.lin([A.Sh.r(t), Nat.mul(Nt.Flat.size(j), 2n+A.Sh.r(t)), Nat.mul(Nt.Flat.size(j), 1n+A.Sh.r(t)), b, A.Flat.end(f)], L.P{L.C{2n}, L.V{3n}}, L.V{4n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{0n}}, L.P{L.V{1n}, L.V{2n}}}, L.V{3n}}, L.V{4n}}], (hi, Unit{}), {==}) : Ao.In(f, 1n+b)}
      t.map(Set.whole(), Set.newest(), q1, Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, [Nt.Wd.num{Ver(t, j, b, us)}, Nt.Wd.num{Nt.Flat.size(j)}]), l, s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, row), t.whole(q1, f, ds, max, a, s0, k, i, v, row, t, b, y, ea, tw, s, fs, j, es, us, h, cw, cap, hi, near(K.eq.nat(Ver(t, j, b, us), a, c1)), Ae.known(Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j)))),
        +o => g => Inl{(yes(Nt.State.test(s, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(7n)), Rt.L(3n), l), Nat.is_eq(Ver(t, j, b, us), a), True{}, newest.test(s, Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, Ver(t, j, b, us), ft), c1), (Nt.Wd.num{Nt.Flat.size(j)}, (Ao.fetch(s, f, Nt.State.exp(s, Rt.Plus(Set.b(), Rt.N(1n)), l), 1n+b, Nt.Wd.num{Nt.Flat.size(j)}, hf, size.exp(s, Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, [Nt.Wd.num{Ver(t, j, b, us)}], Ft.below(1n+b, A.Flat.end(f), cap, L.lin([A.Sh.r(t), Nat.mul(Nt.Flat.size(j), 2n+A.Sh.r(t)), Nat.mul(Nt.Flat.size(j), 1n+A.Sh.r(t)), b, A.Flat.end(f)], L.P{L.C{1n}, L.V{3n}}, L.V{4n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{0n}}, L.P{L.V{1n}, L.V{2n}}}, L.V{3n}}, L.V{4n}}], (hi, Unit{}), {==})), Ft.below(b, A.Flat.end(f), cap, L.lin([A.Sh.r(t), Nat.mul(Nt.Flat.size(j), 2n+A.Sh.r(t)), Nat.mul(Nt.Flat.size(j), 1n+A.Sh.r(t)), b, A.Flat.end(f)], L.V{3n}, L.V{4n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{0n}}, L.P{L.V{1n}, L.V{2n}}}, L.V{3n}}, L.V{4n}}], (hi, Unit{}), {==}))), ib, size), g)))})
    case Inr{+c1}:
      +l = Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, [Nt.Wd.num{Ver(t, j, b, us)}])
      t.map(Set.some(), Set.newest(), q1, l, l, s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, row), t.some(q1, f, ds, max, a, s0, k, i, v, row, t, b, y, ea, tw, s, fs, [Nt.Wd.num{Ver(t, j, b, us)}], cw, h),
        +o => g => Inr{(yes(Nt.State.test(s, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(7n)), Rt.L(3n), l), Nat.is_eq(Ver(t, j, b, us), a), False{}, newest.test(s, Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, Ver(t, j, b, us), ft), c1), g)})

# The whole code
# --------------

def count.w(s: Nt.State, +a: Nat, +s0: Nat, +k: Nat, +deep: Sp.Le(k, Nt.Flat.depth())) -> Cw(s, Nt.Wd.arr{a, s0, k}, Nt.Flat.size(k)):
  match s:
    case Nt.State{_, _, _, _, _}:
      An.count(a, s0, k, Nt.Wd.none{}, Nt.Wd.none{}, deep)

def t.test(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>,
  +h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1), +has: A.Dir.has(ds, b, A.Blk{t, j, es, us}), +at: {A.Vers.at(A.Sh.r(t), us, es, Ase.First(t, Nt.Flat.size(j), b), a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>},
  +hb: Al.Block.is(A.Blk{t, j, es, us}, b, Nt.Flat.ws(f), A.Dir.end(ds)), +g: Al.Block.is(A.Blk{t, j, es, us}, b, Nt.Flat.ws(f), A.Dir.end(ds))) -> T(Set.test(), q1, Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, Nil{}), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, row)):
  (_, (+hm, (+hf, (_, (+flat, (+good, _)))))) = h
  (((((_, (+dj, (+len, +few))), _), (+top, (+size, _)))), (_, +hi0)) = g
  +n = Nt.Flat.size(j)
  +u = Ver(t, j, b, us)
  +end = A.Flat.end(f)
  +c = As.flat.cap(f, ds, max, hm, flat)
  +hi = {K.le.trans(Nat.add(Ase.Size(t, n), b), A.Dir.end(ds), end, hi0, flat.end(f, ds, max, flat)) : Sp.Le(Nat.add(Ase.Size(t, Nt.Flat.size(j)), b), A.Flat.end(f))}
  +hu = {K.le.trans(2n+Nat.add(A.Sh.r(t), u), Nat.add(Ase.Size(t, n), b), end, Am.olds.end(A.Sh.r(t), us, n, b, few), hi) : Sp.Le(2n+Nat.add(A.Sh.r(t), u), end)}
  +ft = Ft.below(u, end, c, L.lin([u, end, A.Sh.r(t)], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{2n}, L.P{L.V{2n}, L.V{0n}}}, L.V{1n}}], (hu, Unit{}), {==}))
  +dk = Ac.good.deep(t, k, i, s0, ea, row, good)
  +w = {Nt.Wd.arr{a, s0, k} : Nt.Wd}
  +cw = {count.w(s, a, s0, k, dk) : Cw(s, w, Nt.Flat.size(k))}
  +l6 = Ls(w, i, v, a, t, b, tw, Nil{})
  +ib = {L.lin([A.Sh.r(t), Nat.mul(Nt.Flat.size(j), 2n+A.Sh.r(t)), Nat.mul(Nt.Flat.size(j), 1n+A.Sh.r(t)), b, A.Flat.end(f)], L.P{L.C{1n}, L.V{3n}}, L.V{4n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{0n}}, L.P{L.V{1n}, L.V{2n}}}, L.V{3n}}, L.V{4n}}], (hi, Unit{}), {==}) : Ao.In(f, b)}
  +fb = {Ft.below(b, end, c, L.lin([A.Sh.r(t), Nat.mul(Nt.Flat.size(j), 2n+A.Sh.r(t)), Nat.mul(Nt.Flat.size(j), 1n+A.Sh.r(t)), b, A.Flat.end(f)], L.V{3n}, L.V{4n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{0n}}, L.P{L.V{1n}, L.V{2n}}}, L.V{3n}}, L.V{4n}}], (hi, Unit{}), {==})) : {Nt.Nat.fits(b) == True{} : Bool}}
  t.map(Set.newest(), Set.test(), q1, Ls(w, i, v, a, t, b, tw, [Nt.Wd.num{Ver(t, j, b, us)}]), l6, s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, row),
    t.newest(q1, f, ds, max, a, s0, k, i, v, row, t, b, y, ea, tw, s, fs, j, es, us, h, cw, c, hf, hi, size, ft, ev => en => ls => t.near(q1, f, ds, max, a, s0, k, i, v, row, t, b, y, ea, tw, s, fs, j, es, us, h, cw, c, hi, has, at, hb, dj, len, ev, size.inj(j, k, dj, dk, Equal.sym(Nat, Nt.Flat.size(k), n, en)), ls), Ae.known(Nat.is_eq(u, a))),
    +o => d => (Nt.Wd.num{u}, (Ao.fetch(s, f, Nt.State.exp(s, Set.b(), l6), b, Nt.Wd.num{u}, hf, b.exp(s, w, i, v, a, t, b, tw, Nil{}, fb), ib, top), d)))
def facts.mem(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +s: Nt.State, +fs: List<&2, Nt.Fun>, h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1)) -> A.Flat.is(f, ds, max):
  (_, (_, (_, (_, (a1, _))))) = h
  a1

def facts.from(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +s: Nt.State, +fs: List<&2, Nt.Fun>, h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1)) -> Af.Source(ds, t, b, y, a, ea):
  (_, (_, (_, (_, (_, (_, (a1, _))))))) = h
  a1

def t.block(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1), +from: Af.Source(ds, t, b, y, a, ea)) -> T(Set.test(), q1, Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, Nil{}), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, row)):
  match y from:
    case A.Blk{+u, +j, +es, +us} Tuple{+has, Tuple{+e0, +at}}:
      +e = {e0 : {u == t : A.Sh}}
      +x = {A.Blk{u, j, es, us} : A.Blk}
      +g = {(%Equal.sym(A.Sh, u, t, e) : Facts(f, ds, max, a, s0, k, i, v, row, _, b, x, ea, s, fs, q1); h) : Facts(f, ds, max, a, s0, k, i, v, row, u, b, x, ea, s, fs, q1)}
      +hb = {Al.dir.block(ds, Nt.Flat.ws(f), b, x, flat.in(f, ds, max, facts.mem(q1, f, ds, max, a, s0, k, i, v, row, t, b, x, ea, s, fs, h)), has) : Al.Block.is(x, b, Nt.Flat.ws(f), A.Dir.end(ds))}
      %e : T(Set.test(), q1, Ls(Nt.Wd.arr{a, s0, k}, i, v, a, _, b, tw, Nil{}), s, fs, ds, max, k, Ac.Copy.tree(_, k, i, s0, ea, row))
      t.test(q1, f, ds, max, a, s0, k, i, v, row, u, b, x, ea, tw, s, fs, j, es, us, g, has, at, hb, hb)
    case A.Gap{_} Tuple{_, Tuple{_, at}}:
      K.none.some(List<&2, A.Row()>, T(Set.test(), q1, Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, tw, Nil{}), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, row)), ea, at)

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
  goes: Ali.Goes(Set.test(), Set.alike(), q1, Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, A.Sh.wd(u, c), Nil{}), s, fs), g: @+x: Nt.Res -> D.Does(Set.shaped(), q1, Ls(Nt.Wd.arr{a, s0, k}, i, v, a, t, b, A.Sh.wd(u, c), Nil{}), s, fs, x) -> {o == x : Nt.Res}) -> Ad2.Tries(ds, max, s, o, k, Ac.Copy.tree(t, k, i, s0, ea, row)):
  +w = {Nt.Wd.arr{a, s0, k} : Nt.Wd}
  +l = Ls(w, i, v, a, t, b, A.Sh.wd(u, c), Nil{})
  t.to(Set.shaped(), q1, l, s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, row), o,
    t.map(Set.test(), Set.shaped(), q1, l, l, s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, row), t.block(q1, f, ds, max, a, s0, k, i, v, row, t, b, y, ea, A.Sh.wd(u, c), s, fs, h, facts.from(q1, f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, h)), +x => d => some.does(q1, w, i, v, a, t, b, u, c, s, fs, x, goes(x)(d))), g)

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

def set.cases(+p: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Set.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +deep: Sp.Le(k, Nt.Flat.depth()), +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +le: Sp.Le(Nat.add(Nt.Flat.size(k), s0), A.Els.len(ea)), +sh: A.Sh.fine(t), +fe: A.Els.fine(A.Sh.r(t), ea), +from: Af.Source(ds, t, b, y, a, ea),
  +steps: Sp.Le(Ac.Steps(max), p), +ft: {Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool},
+hd: Heads(s, Nt.Wd.arr{a, s0, k}, i, v, a, t, b),
  +h: Ash.Shaped(s, v, Ash.Shape.run(p, v, s, fs))) ->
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
          (found, (hm, (hf, (hx, (flat, ((deep, (lt, (le, (sh, (row.sh(t, u, row, eq, sc), fe))))), (from, (steps, val)))))))), goes, +x => d => head.of(p, w, i, v, a, t, b, A.Sh.wd(u, c), s, fs, x, found, hd, e, d))))))},
        goes => Inl{head.of(p, w, i, v, a, t, b, A.Sh.wd(u, c), s, fs, Nt.Res.ret{Nt.Wd.none{}, s}, found, hd, e, some.does(p, w, i, v, a, t, b, u, c, s, fs, Nt.Res.ret{Nt.Wd.none{}, s}, goes(Nt.Res.ret{Nt.Wd.none{}, s})(Ar.ret.does(s, p, Nt.Wd.none{}, l, fs))))})

def set.shaped(+p: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Set.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +good: Known(ds, t, k, i, s0, ea, b, y, a), +steps: Sp.Le(Ac.Steps(max), p), +word: Sp.And(A.Is(Nt.Flat.ws(f), a, A.Sh.wd(t, b)), Sp.Le(2n+Nat.add(A.Sh.r(t), a), A.Flat.end(f))), +h: Ash.Shaped(s, v, Ash.Shape.run(p, v, s, fs))) ->
  An2.Made(v, ds, max, s, Set.run(1n+p, Nt.Wd.arr{a, s0, k}, i, v, s, fs), k, An2.Act.put{i, A.Els.tree(t, k, s0, ea)}):
  (((+deep, (+lt, +le)), (+sh, (+fe, +from)))) = good
  (+iw, +hi) = word
  +end = A.Flat.end(f)
  +w = {Nt.Wd.arr{a, s0, k} : Nt.Wd}
  +c = As.flat.cap(f, ds, max, hm, flat)
  +r = A.Sh.r(t)
  +ia = {L.lin([a, r, end], L.P{L.C{1n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.C{2n}, L.P{L.V{1n}, L.V{0n}}}, L.V{2n}}], (hi, Unit{}), {==}) : Ao.In(f, a)}
  +fa = {Ft.below(a, end, c, L.lin([a, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], (ia, Unit{}), {==})) : {Nt.Nat.fits(a) == True{} : Bool}}
  +ft = {Ac.sh.fits(t, sh) : {Nt.Nat.fits(r) == True{} : Bool}}
  +e1 = {adr.w(s, a, s0, k, i, v, fa) : {Nt.State.exp(s, Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), [w, Nt.Wd.num{i}, v]) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}}
  +l3 = {[w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}] : List<&2, Nt.Wd>}
  +e2 = {Ao.fetch(s, f, Nt.State.exp(s, Rt.L(3n), l3), a, A.Sh.wd(t, b), hf, loc.exp(s, 3n, l3, Nt.Wd.adr{a}, {==}), ia, iw) : {Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, Rt.L(3n), l3)) == Some{A.Sh.wd(t, b)} : Maybe<&2, Nt.Wd>}}
  +e3 = width.exp(s, w, i, v, a, t, b, ft)
  +l5 = {[w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}, A.Sh.wd(t, b), Nt.Wd.num{r}] : List<&2, Nt.Wd>}
  +e4 = val.exp(s, l5, v, {==})
  +o = Set.run(1n+p, w, i, v, s, fs)
  set.cases(p, a, s0, k, i, v, ds, t, b, y, ea, max, s, f, fs, found, hm, hf, hx, flat, deep, lt, le, sh, fe, from, steps, ft, (e1, (e2, (e3, e4))), h)

def set.sees(+p: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +ds: List<&2, A.Blk>, +t: A.Sh, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Set.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +good: Set.good(t, k, i, s0, ea), +sees: A.Dir.sees(ds, a, t, ea), +steps: Sp.Le(Ac.Steps(max), p), +h: Ash.Shaped(s, v, Ash.Shape.run(p, v, s, fs))) ->
  An2.Made(v, ds, max, s, Set.run(1n+p, Nt.Wd.arr{a, s0, k}, i, v, s, fs), k, An2.Act.put{i, A.Els.tree(t, k, s0, ea)}):
  (+b, (+y, (+has, (+sh, +at)))) = sees
  +fi = {Ace.dir.fine(ds, Nt.Flat.ws(f), a, t, ea, flat.in(f, ds, max, flat), (b, (y, (has, (sh, at))))) : Sp.And(A.Sh.fine(t), A.Els.fine(A.Sh.r(t), ea))}
  set.shaped(p, a, s0, k, i, v, ds, t, b, y, ea, max, s, f, fs, found, hm, hf, hx, flat, (good, (L.fst(A.Sh.fine(t), A.Els.fine(A.Sh.r(t), ea), fi), (L.snd(A.Sh.fine(t), A.Els.fine(A.Sh.r(t), ea), fi), (has, (sh, at))))), steps,
    Ag.blk.word(y, a, t, b, ea, Nt.Flat.ws(f), A.Flat.end(f), Ag.dir.is(ds, f, max, b, y, flat, has), sh, at), h)

# LAW: an array with v in place of the element i. Or none: there is no memory for it, or v is no
# element of its shape. Arrays that were there stay
def set.run(q: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +ds: List<&2, A.Blk>, +t: A.Sh, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Set.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +good: Set.good(t, k, i, s0, ea), +sees: A.Dir.sees(ds, a, t, ea), +known: Ash.Known(s, v), +steps: Sp.Le(1n+Ac.Steps(max), q)) ->
  An2.Made(v, ds, max, s, Set.run(q, Nt.Wd.arr{a, s0, k}, i, v, s, fs), k, An2.Act.put{i, A.Els.tree(t, k, s0, ea)}):
  match q:
    case 0n:
      K.ff(An2.Made(v, ds, max, s, Set.run(0n, Nt.Wd.arr{a, s0, k}, i, v, s, fs), k, An2.Act.put{i, A.Els.tree(t, k, s0, ea)}), steps)
    case 1n+(+p):
      set.sees(p, a, s0, k, i, v, ds, t, ea, max, s, f, fs, found, hm, hf, hx, flat, good, sees, steps, Ash.shape.run(p, v, s, fs, set.shape(fs, found), L.lin([p], L.C{10n}, L.V{0n}, [L.F{L.C{12n}, L.V{0n}}], (An2.some.steps(max, p, f, ds, flat, steps), Unit{}), {==}), known))
