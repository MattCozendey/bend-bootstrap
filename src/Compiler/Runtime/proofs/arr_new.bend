# arrays: Rt.array.new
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
import ./arr_gap.bend as Arg
import ./arr_row.bend as Aw
import ./arr_cell.bend as Ace
import ./arr_shape.bend as Ash

# The number of elements
# ----------------------

def Shls(n: Nat) -> Data:
  match n:
    case 0n:
      {U32.shln(1, 0n) == An.Pow(0n) : U32}
    case 1n+(+p):
      Sp.And({U32.shln(1, 1n+p) == An.Pow(1n+p) : U32}, Shls(p))

def shls.at(n: Nat, +k: Nat, h: Shls(n), le: Sp.Alt(Sp.Le(n, k), Sp.Le(1n+k, n)), +top: Sp.Le(k, n)) -> {U32.shln(1, k) == An.Pow(k) : U32}:
  match n h le:
    case 0n h0 _:
      %Equal.sym(Nat, k, 0n, K.le.zero(k, top)) : {U32.shln(1, _) == An.Pow(_) : U32}
      h0
    case 1n+(+p) Tuple{e, _} Inl{l}:
      %L.le.anti(1n+p, k, l, top) : {U32.shln(1, _) == An.Pow(_) : U32}
      e
    case 1n+(+p) Tuple{_, more} Inr{+l}:
      shls.at(p, k, more, M.le.or(p, k), l)

def shls() -> Shls(22n):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))))))))))))))))))

def shl(+k: Nat, +deep: Sp.Le(k, Nt.Flat.depth())) -> {U32.to_nat(U32.shln(1, k)) == Nt.Flat.size(k) : Nat}:
  %Equal.sym(U32, U32.shln(1, k), An.Pow(k), shls.at(22n, k, shls(), M.le.or(22n, k), deep)) : {U32.to_nat(_) == Nt.Flat.size(k) : Nat}
  An.pow.nat(k, deep)

def New.count() -> Nt.Exp:
  Rt.Op1(Nt.Op.num{}, Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, Sl.Exp.u32(1), Rt.L(0n)})

def wd.u32(x: U32) -> {Maybe.bind(&2, Nt.Wd, Nt.Wd, Some{Nt.Number.wd(Nt.Number.u32{x})}, w => Nt.Wd.fit(w)) == Some{Nt.Number.wd(Nt.Number.u32{x})} : Maybe<&2, Nt.Wd>}:
  match x:
    case U32{_}:
      {==}

def count.at(s: Nt.State, +k: Nat, +v: Nt.Wd, +tw: Nt.Wd, +deep: Sp.Le(k, Nt.Flat.depth())) -> {Nt.State.exp(s, New.count(), [Nt.Wd.nat{k}, v, tw]) == Some{Nt.Wd.num{Nt.Flat.size(k)}} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      An.count.of(U32.shln(1, k), Nt.Flat.size(k), Nt.Wd.none{}, shl(k, deep), An.size.fits(k, deep))

# The run
# -------

def New.run(+k: Nat, +j: Nat, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Sl.Rt.array.new()}, [Nt.Wd.nat{j}, v], s, fs)

def New.code(+fs: List<&2, Nt.Fun>) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.array.new()}) == Some{Rt.Fun.array.new()} : Maybe<&2, Nt.Fun>}

def New.found(+fs: List<&2, Nt.Fun>) -> Data:
  Sp.And(New.code(fs), Sp.And(Ash.Shape.found(fs), Sp.And(Arg.Room.found(fs), Sp.And(Af.Fill.found(fs), Ase.Seal.found(fs)))))

def new.fun(+fs: List<&2, Nt.Fun>, h: New.found(fs)) -> New.code(fs):
  (a, _) = h
  a

def new.shape(+fs: List<&2, Nt.Fun>, h: New.found(fs)) -> Ash.Shape.found(fs):
  (_, (a, _)) = h
  a

def new.room(+fs: List<&2, Nt.Fun>, h: New.found(fs)) -> Arg.Room.found(fs):
  (_, (_, (a, _))) = h
  a

def new.fill(+fs: List<&2, Nt.Fun>, h: New.found(fs)) -> Af.Fill.found(fs):
  (_, (_, (_, (a, _)))) = h
  a

def new.seal(+fs: List<&2, Nt.Fun>, h: New.found(fs)) -> Ase.Seal.found(fs):
  (_, (_, (_, (_, a)))) = h
  a

def New.b() -> Nt.Exp:
  Rt.Adr(0n, Rt.L(5n))

def New.at(+j: Nt.Exp) -> Nt.Exp:
  Rt.Block.at(New.b(), Rt.L(4n), j)

# the code after Rt.array.room
def New.rest() -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.array.fill(), [Rt.L(1n), New.at(Rt.N(0n)), New.at(Rt.L(3n)), Rt.Num(New.at(Rt.L(3n))), Rt.L(4n)], Rt.Go(Rt.Rt.array.seal(), [New.b(), Rt.L(3n), Rt.L(2n)])}

def New.if() -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(5n), Rt.Ret(Nt.Wd.none{}), New.rest())

# the code after Rt.array.shape
def New.more() -> Nt.Ins:
  Nt.Ins.let{New.count(), Nt.Ins.let{Rt.Shape.width(Rt.L(2n)), Nt.Ins.call{Rt.Rt.array.room(), [Rt.Block.size(Rt.L(4n), Rt.L(3n))], New.if()}}}

def New.start() -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(2n), Rt.Ret(Nt.Wd.none{}), New.more())

def New.ls(+j: Nat, +v: Nt.Wd, +tw: Nt.Wd, +n: Nat, +r: Nat, rest: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  Con{Nt.Wd.nat{j}, Con{v, Con{tw, Con{Nt.Wd.num{n}, Con{Nt.Wd.num{r}, rest}}}}}

def v.at(s: Nt.State, +j: Nat, +v: Nt.Wd) -> {Nt.State.exps(s, [Rt.L(1n)], [Nt.Wd.nat{j}, v]) == Some{[v]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}

def new.head(+q: Nat, +j: Nat, +v: Nt.Wd, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res, found: New.found(fs), +e: {Ash.Shape.run(q, v, s, fs) == Nt.Res.ret{tw, s} : Nt.Res}, h: D.Does(New.start(), q, [Nt.Wd.nat{j}, v, tw], s, fs, o)) -> {New.run(1n+q, j, v, s, fs) == o : Nt.Res}:
  D.fun.run(Rt.Fun.array.new(), q, [Nt.Wd.nat{j}, v], s, fs, o, new.fun(fs, found), {==}, ([v], (tw, (s, (v.at(s, j, v), (e, h))))))

# the value has no shape
def new.none(+q: Nat, +j: Nat, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> D.Does(New.start(), q, [Nt.Wd.nat{j}, v, Nt.Wd.none{}], s, fs, Nt.Res.ret{Nt.Wd.none{}, s}):
  +ls = {[Nt.Wd.nat{j}, v, Nt.Wd.none{}] : List<&2, Nt.Wd>}
  Inl{(Ar.none.test(s, 2n, Nt.Wd.none{}, True{}, ls, {==}, {==}), Ar.ret.does(s, q, Nt.Wd.none{}, ls, fs))}

def sh.some(t: A.Sh, +b: Nat) -> {Nt.Exp.test.run(Nt.Test.none{}, Some{A.Sh.wd(t, b)}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}:
  match t:
    case A.Sh{_, _, _}:
      {==}

def new.body(+q: Nat, +j: Nat, +v: Nt.Wd, +t: A.Sh, +b0: Nat, +n: Nat, +r: Nat, +z: Nat, +s: Nt.State, +x: Nt.Wd, +u: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res,
  a: {Nt.State.exp(s, New.count(), [Nt.Wd.nat{j}, v, A.Sh.wd(t, b0)]) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}, c: {Nt.State.exp(s, Rt.Shape.width(Rt.L(2n)), [Nt.Wd.nat{j}, v, A.Sh.wd(t, b0), Nt.Wd.num{n}]) == Some{Nt.Wd.num{r}} : Maybe<&2, Nt.Wd>},
  b: {Nt.State.exps(s, [Rt.Block.size(Rt.L(4n), Rt.L(3n))], New.ls(j, v, A.Sh.wd(t, b0), n, r, Nil{})) == Some{[Nt.Wd.num{z}]} : Maybe<&2, List<&2, Nt.Wd>>}, room: {Arg.Room.run(q, z, s, fs) == Nt.Res.ret{x, u} : Nt.Res},
  g: D.Does(New.if(), q, New.ls(j, v, A.Sh.wd(t, b0), n, r, [x]), u, fs, o)) -> D.Does(New.start(), q, [Nt.Wd.nat{j}, v, A.Sh.wd(t, b0)], s, fs, o):
  Inr{(Ar.none.test(s, 2n, A.Sh.wd(t, b0), False{}, [Nt.Wd.nat{j}, v, A.Sh.wd(t, b0)], {==}, sh.some(t, b0)), (Nt.Wd.num{n}, (a, (Nt.Wd.num{r}, (c, ([Nt.Wd.num{z}], (x, (u, (b, (room, g))))))))))}

def size.at(s: Nt.State, +j: Nat, +v: Nt.Wd, +tw: Nt.Wd, +n: Nat, +r: Nat, +fits: {Nt.Nat.fits(A.Block.size(r, n)) == True{} : Bool}) ->
  {Nt.State.exps(s, [Rt.Block.size(Rt.L(4n), Rt.L(3n))], New.ls(j, v, tw, n, r, Nil{})) == Some{[Nt.Wd.num{A.Block.size(r, n)}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      Ao.cons(Ase.Size.exp(Some{Nt.Wd.num{r}}, Some{Nt.Wd.num{n}}), Nt.Wd.num{A.Block.size(r, n)}, Some{Nil{}}, Nil{}, Ase.size.exp(Some{Nt.Wd.num{r}}, Some{Nt.Wd.num{n}}, r, n, {==}, {==}, fits), {==})

# there is no memory
def new.no(+q: Nat, +ls: List<&2, Nt.Wd>, +t: Nt.State, +fs: List<&2, Nt.Fun>, +has: {Nt.Wds.get(ls, 5n) == Some{Nt.Wd.none{}} : Maybe<&2, Nt.Wd>}) -> D.Does(New.if(), q, ls, t, fs, Nt.Res.ret{Nt.Wd.none{}, t}):
  Inl{(Ar.none.test(t, 5n, Nt.Wd.none{}, True{}, ls, has, {==}), Ar.ret.does(t, q, Nt.Wd.none{}, ls, fs))}

def new.yes(+q: Nat, +j: Nat, +v: Nt.Wd, +tw: Nt.Wd, +n: Nat, +r: Nat, +b: Nat, +a: Nat, +e: Nat, +t: Nt.State, +u: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res,
  es: {Nt.State.exps(t, [Rt.L(1n), New.at(Rt.N(0n)), New.at(Rt.L(3n)), Rt.Num(New.at(Rt.L(3n))), Rt.L(4n)], New.ls(j, v, tw, n, r, [Nt.Wd.num{b}])) == Some{[v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{e}, Nt.Wd.num{r}]} : Maybe<&2, List<&2, Nt.Wd>>},
  fill: {Af.Fill.run(q, v, a, e, e, r, t, fs) == Nt.Res.ret{Nt.Wd.num{0n}, u} : Nt.Res}, e2: {Nt.State.exps(u, [New.b(), Rt.L(3n), Rt.L(2n)], New.ls(j, v, tw, n, r, [Nt.Wd.num{b}, Nt.Wd.num{0n}])) == Some{[Nt.Wd.adr{b}, Nt.Wd.num{n}, tw]} : Maybe<&2, List<&2, Nt.Wd>>},
  h: {Sp.Fn.run(q, Nt.Fn.rt{Rt.Rt.array.seal()}, [Nt.Wd.adr{b}, Nt.Wd.num{n}, tw], u, fs) == o : Nt.Res}) -> D.Does(New.if(), q, New.ls(j, v, tw, n, r, [Nt.Wd.num{b}]), t, fs, o):
  Inr{(Ar.none.test(t, 5n, Nt.Wd.num{b}, False{}, New.ls(j, v, tw, n, r, [Nt.Wd.num{b}]), {==}, {==}), ([v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{e}, Nt.Wd.num{r}], (Nt.Wd.num{0n}, (u, (es, (fill, ([Nt.Wd.adr{b}, Nt.Wd.num{n}, tw], (e2, h))))))))}

def seal.args(u: Nt.State, +j: Nat, +v: Nt.Wd, +tw: Nt.Wd, +n: Nat, +r: Nat, +b: Nat, +fb: {Nt.Nat.fits(b) == True{} : Bool}) ->
  {Nt.State.exps(u, [New.b(), Rt.L(3n), Rt.L(2n)], New.ls(j, v, tw, n, r, [Nt.Wd.num{b}, Nt.Wd.num{0n}])) == Some{[Nt.Wd.adr{b}, Nt.Wd.num{n}, tw]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.cons(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{b}), Nt.Wd.adr{b}, Some{[Nt.Wd.num{n}, tw]}, [Nt.Wd.num{n}, tw], Ac.b.exp(b, fb), {==})

def fill.args(t: Nt.State, +j: Nat, +v: Nt.Wd, +tw: Nt.Wd, +n: Nat, +r: Nat, +b: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +hi: Sp.Le(Nat.add(A.Block.size(r, n), b), end)) ->
  {Nt.State.exps(t, [Rt.L(1n), New.at(Rt.N(0n)), New.at(Rt.L(3n)), Rt.Num(New.at(Rt.L(3n))), Rt.L(4n)], New.ls(j, v, tw, n, r, [Nt.Wd.num{b}])) ==
    Some{[v, Nt.Wd.adr{2n+b}, Nt.Wd.adr{A.Block.first(r, n, b)}, Nt.Wd.num{A.Block.first(r, n, b)}, Nt.Wd.num{r}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match t:
    case Nt.State{_, _, _, _, _}:
      +p = A.Block.first(r, n, b)
      +x = Nat.mul(n, 1n+r)
      +y = Nat.mul(n, 2n+r)
      +hz = {hi : Sp.Le(Nat.add(Nat.add(4n+r, Nat.add(y, x)), b), end)}
      +x1 = Ac.Place.exp(b, r, 0n)
      +x2 = Ac.Place.exp(b, r, n)
      +e2 = {Ac.at.exp(b, r, n, end, c, L.lin([b, end, r, x, y], L.P{L.V{2n}, L.P{L.V{3n}, L.P{L.C{2n}, L.V{0n}}}}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{2n}}, L.P{L.V{4n}, L.V{3n}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==})) : {x2 == Some{Nt.Wd.adr{p}} : Maybe<&2, Nt.Wd>}}
      +x3 = {Nt.Exp.op.run(Nt.Op.span{}, x2, Some{Nt.Wd.adr{0n}}) : Maybe<&2, Nt.Wd>}
      +l4 = {[Nt.Wd.num{r}] : List<&2, Nt.Wd>}
      +m3 = {Nt.Wds.cons(x3, Some{l4}) : Maybe<&2, List<&2, Nt.Wd>>}
      +m2 = {Nt.Wds.cons(x2, m3) : Maybe<&2, List<&2, Nt.Wd>>}
      Ao.cons(Some{v}, v, Nt.Wds.cons(x1, m2), Con{Nt.Wd.adr{2n+b}, Con{Nt.Wd.adr{p}, Con{Nt.Wd.num{p}, l4}}}, {==},
        Ao.cons(x1, Nt.Wd.adr{2n+b}, m2, Con{Nt.Wd.adr{p}, Con{Nt.Wd.num{p}, l4}}, Ac.at.exp(b, r, 0n, end, c, L.lin([b, end, r, x, y], L.P{L.V{2n}, L.P{L.C{2n}, L.V{0n}}}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{2n}}, L.P{L.V{4n}, L.V{3n}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==})),
          Ao.cons(x2, Nt.Wd.adr{p}, m3, Con{Nt.Wd.num{p}, l4}, e2,
            Ao.cons(x3, Nt.Wd.num{p}, Some{l4}, l4, Ao.op.at(Nt.Op.span{}, x2, Some{Nt.Wd.adr{0n}}, Nt.Wd.adr{p}, Nt.Wd.adr{0n}, Some{Nt.Wd.num{p}}, e2, {==}, Ao.num.adr(p, Ft.below(p, end, c, L.lin([b, end, r, x, y], L.P{L.V{3n}, L.P{L.C{2n}, L.V{0n}}}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{2n}}, L.P{L.V{4n}, L.V{3n}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==})))), {==}))))

# The whole run
# -------------

def New.tree(+t: A.Sh, +j: Nat, +w: List<&2, Nt.Wd>) -> Sp.Tree:
  At.Tree.all(j, A.Row.tree(t, w))

def new.last(+q: Nat, +t: A.Sh, +b0: Nat, +j: Nat, +w: List<&2, Nt.Wd>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: New.found(fs), +o: Nt.Res, +ra: Nt.Res, +deep: Sp.Le(j, Nt.Flat.depth()), +sh: A.Sh.fine(t), +sc: A.Row.is(A.Sh.r(t), w), +b: Nat, +room: Ac.Copy.room(t, j, ds, max, b, s),
  h: Af.Ended(A.Sh.r(t), s, Nt.State.flat(s), At.Els.all(Nt.Flat.size(j), w, Ase.First(t, Nt.Flat.size(j), b)), 2n+b, ra),
  g: @+u: Nt.State -> @+x: Nt.Res -> {ra == Nt.Res.ret{Nt.Wd.num{0n}, u} : Nt.Res} -> {Ase.Seal.run(1n+q, b, Nt.Flat.size(j), t, b0, u, fs) == x : Nt.Res} -> {o == x : Nt.Res}) -> Ad2.Gives(ds, max, s, o, j, New.tree(t, j, w)):
  (+flat, (+c, (+place, +hi))) = room
  (+u, (+e, fd)) = h
  +r = A.Sh.r(t)
  +n = Nt.Flat.size(j)
  +p = Ase.First(t, n, b)
  +es = At.Els.all(n, w, p)
  +f = Nt.State.flat(s)
  +lp = {Ac.loop.of(r, ds, max, Ase.Size(t, n), b, s, u, f, es, Ac.loop.fit(r, A.Els.len(es), n, b, At.all.len(n, w, p)), place, flat, fd) : Sp.And(As.Moves(s, u), Ac.Loop(r, ds, max, Ase.Size(t, n), b, f, Nt.State.flat(u), es))}
  Ac.gives.up(ds, max, s, u, Ase.Seal.run(1n+q, b, n, t, b0, u, fs), o, j, New.tree(t, j, w), L.fst(As.Moves(s, u), Ac.Loop(r, ds, max, Ase.Size(t, n), b, f, Nt.State.flat(u), es), lp),
    Ac.loop.seal(q, t, b0, j, es, New.tree(t, j, w), ds, max, b, u, f, Nt.State.flat(u), fs, new.seal(fs, found), {==}, c, (sh, (deep, (At.all.len(n, w, p), (Ad2.all.marked(n, w, p), Ad2.all.fine(r, n, w, p, sc))))), hi,
      Equal.sym(Sp.Tree, A.Els.tree(t, j, 0n, es), New.tree(t, j, w), At.tree.all(t, j, n, w, p, 0n, L.le.eq(Nat.add(n, 0n), n, K.add.zero(n)))), L.snd(As.Moves(s, u), Ac.Loop(r, ds, max, Ase.Size(t, n), b, f, Nt.State.flat(u), es), lp)),
    +x => i => g(u, x, e, i))

def new.some(+q: Nat, +t: A.Sh, +b0: Nat, +j: Nat, +v: Nt.Wd, +w: List<&2, Nt.Wd>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +u: Nt.State, +fs: List<&2, Nt.Fun>, +found: New.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +deep: Sp.Le(j, Nt.Flat.depth()), +sh: A.Sh.fine(t), +sc: A.Row.is(A.Sh.r(t), w), +val: Aw.Val(s, v, w),
  +es: {Ash.Shape.run(1n+q, v, s, fs) == Nt.Res.ret{A.Sh.wd(t, b0), s} : Nt.Res}, +flat: A.Flat.is(Nt.State.flat(u), ds, max), +b: Nat, +place: Af.Place(ds, Nt.Flat.ws(Nt.State.flat(u)), Ase.Size(t, Nt.Flat.size(j)), b), +hi: Sp.Le(Nat.add(Ase.Size(t, Nt.Flat.size(j)), b), A.Flat.end(Nt.State.flat(u))), +steps: Sp.Le(Ac.Steps(max), 2n+q),
  +room: {Arg.Room.run(1n+q, Ase.Size(t, Nt.Flat.size(j)), s, fs) == Nt.Res.ret{Nt.Wd.num{b}, u} : Nt.Res}, +mv: As.Moves(s, u)) -> Ad2.Gives(ds, max, s, New.run(2n+q, j, v, s, fs), j, New.tree(t, j, w)):
  +n = Nt.Flat.size(j)
  +r = A.Sh.r(t)
  +f = Nt.State.flat(u)
  +end = A.Flat.end(f)
  +tw = A.Sh.wd(t, b0)
  +p = Ase.First(t, n, b)
  +xx = Nat.mul(n, 1n+r)
  +yy = Nat.mul(n, 2n+r)
  +c = As.flat.cap(f, ds, max, hm, flat)
  +hz = {hi : Sp.Le(Nat.add(Nat.add(4n+r, Nat.add(yy, xx)), b), end)}
  +mo = {Ad2.end.most(f, ds, max, flat) : Sp.Le(end, Ad2.Most(max))}
  +nx = {Ace.mul.up(n, r) : Sp.Le(n, xx)}
  +sz = {Ft.below(Ase.Size(t, n), end, c, K.le.trans(Ase.Size(t, n), Nat.add(Ase.Size(t, n), b), end, K.le.add(Ase.Size(t, n), b), hi)) : {Nt.Nat.fits(A.Block.size(r, n)) == True{} : Bool}}
  +fb = {Ft.below(b, end, c, L.lin([b, end, r, xx, yy], L.V{0n}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{2n}}, L.P{L.V{4n}, L.V{3n}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==})) : {Nt.Nat.fits(b) == True{} : Bool}}
  +len = {L.fst({List.length(&2, Nt.Wd, w) == r : Nat}, A.Row.fine(w), sc) : {List.length(&2, Nt.Wd, w) == r : Nat}}
  +run = New.run(2n+q, j, v, s, fs)
  Ac.gives.up(ds, max, s, u, run, run, j, New.tree(t, j, w), mv,
    new.last(q, t, b0, j, w, ds, max, u, fs, found, run, Af.Fill.run(1n+q, v, 2n+b, p, p, r, u, fs), deep, sh, sc, b, (flat, (c, (place, hi))),
      Af.fill.run(1n+q, n, v, w, 2n+b, p, p, r, u, f, fs, new.fill(fs, found), {==}, c, len, {==}, L.lin([b, end, r, xx, yy], L.P{L.V{3n}, L.P{L.C{2n}, L.V{0n}}}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{2n}}, L.P{L.V{4n}, L.V{3n}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==}),
        L.lin([n, end, q, Ad2.Most(max), b, r, xx, yy], L.P{L.C{2n}, L.P{L.V{0n}, L.V{5n}}}, L.P{L.C{1n}, L.V{2n}}, [L.F{L.P{L.V{3n}, L.P{L.V{3n}, L.C{8n}}}, L.P{L.C{2n}, L.V{2n}}}, L.F{L.V{1n}, L.V{3n}}, L.F{L.C{0n}, L.V{3n}}, L.F{L.P{L.P{L.P{L.C{4n}, L.V{5n}}, L.P{L.V{7n}, L.V{6n}}}, L.V{4n}}, L.V{1n}}, L.F{L.V{0n}, L.V{6n}}], (steps, (mo, (K.le.of_zero(Ad2.Most(max)), (hz, (nx, Unit{}))))), {==}), Aw.val.moves(s, u, v, w, mv, val)),
      +u1 => +x => ra => h => new.head(1n+q, j, v, tw, s, fs, x, found, es, new.body(1n+q, j, v, t, b0, n, r, A.Block.size(r, n), s, Nt.Wd.num{b}, u, fs, x, count.at(s, j, v, tw, deep), Ac.width.at(2n, t, b0, [Nt.Wd.nat{j}, v, tw, Nt.Wd.num{n}], s, Ac.sh.fits(t, sh), {==}),
        size.at(s, j, v, tw, n, r, sz), room, new.yes(1n+q, j, v, tw, n, r, b, 2n+b, p, u, u1, fs, x, fill.args(u, j, v, tw, n, r, b, end, c, hi), ra, seal.args(u1, j, v, tw, n, r, b, fb), h)))),
    +x => h => h)

def new.end(+q: Nat, +t: A.Sh, +b0: Nat, +j: Nat, +v: Nt.Wd, +w: List<&2, Nt.Wd>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: New.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +deep: Sp.Le(j, Nt.Flat.depth()), +sh: A.Sh.fine(t), +sc: A.Row.is(A.Sh.r(t), w), +val: Aw.Val(s, v, w),
  +es: {Ash.Shape.run(1n+q, v, s, fs) == Nt.Res.ret{A.Sh.wd(t, b0), s} : Nt.Res}, +steps: Sp.Le(Ac.Steps(max), 2n+q), +fits: {Nt.Nat.fits(Ase.Size(t, Nt.Flat.size(j))) == True{} : Bool}, h: Arg.Roomed(ds, max, Ase.Size(t, Nt.Flat.size(j)), s, Arg.Room.run(1n+q, Ase.Size(t, Nt.Flat.size(j)), s, fs))) ->
  Ad2.Tries(ds, max, s, New.run(2n+q, j, v, s, fs), j, New.tree(t, j, w)):
  match h:
    case Tuple{+x, Tuple{+u, Tuple{ra, Tuple{mv, Tuple{is0, Inl{e}}}}}}:
      +n = Nt.Flat.size(j)
      +r = A.Sh.r(t)
      +tw = A.Sh.wd(t, b0)
      +z = Ase.Size(t, n)
      +r1 = {(%e : {Arg.Room.run(1n+q, z, s, fs) == Nt.Res.ret{_, u} : Nt.Res}; ra) : {Arg.Room.run(1n+q, z, s, fs) == Nt.Res.ret{Nt.Wd.none{}, u} : Nt.Res}}
      Inl{(u, (new.head(1n+q, j, v, tw, s, fs, Nt.Res.ret{Nt.Wd.none{}, u}, found, es, new.body(1n+q, j, v, t, b0, n, r, A.Block.size(r, n), s, Nt.Wd.none{}, u, fs, Nt.Res.ret{Nt.Wd.none{}, u}, count.at(s, j, v, tw, deep), Ac.width.at(2n, t, b0, [Nt.Wd.nat{j}, v, tw, Nt.Wd.num{n}], s, Ac.sh.fits(t, sh), {==}),
        size.at(s, j, v, tw, n, r, fits), r1, new.no(1n+q, New.ls(j, v, tw, n, r, [Nt.Wd.none{}]), u, fs, {==}))), (mv, is0)))}
    case Tuple{+x, Tuple{+u, Tuple{ra, Tuple{+mv, Tuple{is0, Inr{Tuple{+b, Tuple{e, Tuple{place, le}}}}}}}}}:
      +z = Ase.Size(t, Nt.Flat.size(j))
      +r1 = {(%e : {Arg.Room.run(1n+q, z, s, fs) == Nt.Res.ret{_, u} : Nt.Res}; ra) : {Arg.Room.run(1n+q, z, s, fs) == Nt.Res.ret{Nt.Wd.num{b}, u} : Nt.Res}}
      Inr{new.some(q, t, b0, j, v, w, ds, max, s, u, fs, found, hm, deep, sh, sc, val, es, is0, b, place, le, steps, r1, mv)}

# what a run makes with the element x: 2^k of it, or z with it in place of the element i
type Act is Data:
  Act.all{}
  Act.put{i: Nat, z: Sp.Tree}

def Act.tree(m: Act, +k: Nat, +x: Sp.Tree) -> Sp.Tree:
  match m:
    case Act.all{}:
      At.Tree.all(k, x)
    case Act.put{+i, z}:
      At.Tree.put(k, i, x, z)

# the run o makes the array m of v; v that is no element gives none
def Made(+v: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +o: Nt.Res, +k: Nat, +m: Act) -> Data:
  Sp.Alt({o == Nt.Res.ret{Nt.Wd.none{}, s} : Nt.Res}, Hp.Ex(A.Sh, t => Hp.Ex(List<&2, Nt.Wd>, w => Sp.And(Sp.And(Ash.Elem(s, v, t, w), A.Row.is(A.Sh.r(t), w)), Ad2.Tries(ds, max, s, o, k, Act.tree(m, k, A.Row.tree(t, w)))))))

# the memory has two words, so there are steps for the shape
def some.steps(+max: Nat, +q: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +flat: A.Flat.is(f, ds, max), +steps: Sp.Le(Ac.Steps(max), q)) -> Sp.Le(12n, q):
  +a = {Ar.page.two(Nt.Flat.pages(f), Ar.flat.one(f, ds, max, flat)) : Sp.Le(2n, A.Flat.end(f))}
  +mo = {Ad2.end.most(f, ds, max, flat) : Sp.Le(A.Flat.end(f), Ad2.Most(max))}
  L.lin([Ad2.Most(max), q, A.Flat.end(f)], L.C{12n}, L.V{1n}, [L.F{L.P{L.V{0n}, L.P{L.V{0n}, L.C{8n}}}, L.V{1n}}, L.F{L.C{2n}, L.V{2n}}, L.F{L.C{2n}, L.V{2n}}, L.F{L.V{2n}, L.V{0n}}, L.F{L.V{2n}, L.V{0n}}], (steps, (a, (a, (mo, (mo, Unit{}))))), {==})

def new.of(+q: Nat, +j: Nat, +v: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: New.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +deep: Sp.Le(j, Nt.Flat.depth()),
  +steps: Sp.Le(Ac.Steps(max), 2n+q), +h: Ash.Shaped(s, v, Ash.Shape.run(1n+q, v, s, fs))) -> Made(v, ds, max, s, New.run(2n+q, j, v, s, fs), j, Act.all{}):
  match h:
    case Inl{e}:
      Inl{new.head(1n+q, j, v, Nt.Wd.none{}, s, fs, Nt.Res.ret{Nt.Wd.none{}, s}, found, e, new.none(1n+q, j, v, s, fs))}
    case Inr{Tuple{+t, Tuple{+b0, Tuple{+w, Tuple{+e, Tuple{+el, Tuple{+val, Tuple{+sh, +sc}}}}}}}}:
      +z = A.Block.size(A.Sh.r(t), Nt.Flat.size(j))
      +ask = Ad2.ask(t, j, sh, deep)
      Inr{(t, (w, ((el, sc), new.end(q, t, b0, j, v, w, ds, max, s, fs, found, hm, deep, sh, sc, val, e, steps, Ft.asked(z, A.Flat.end(f), As.flat.cap(f, ds, max, hm, flat), ask),
        Arg.room.run(1n+q, z, ds, max, fs, new.room(fs, found), hm, ask, s, f, hf, hx, flat,
          Ac.room.steps(q, ds, max, f, flat, steps))))))}

# LAW: 2^j elements that are v, or none: there is no memory for them, or v is no element
def new.run(q: Nat, +j: Nat, +v: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: New.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +deep: Sp.Le(j, Nt.Flat.depth()), +known: Ash.Known(s, v), +steps: Sp.Le(Ac.Steps(max), q)) -> Made(v, ds, max, s, New.run(q, j, v, s, fs), j, Act.all{}):
  match q:
    case 0n:
      K.ff(Made(v, ds, max, s, New.run(0n, j, v, s, fs), j, Act.all{}), L.lin([Ad2.Most(max)], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{0n}, L.P{L.V{0n}, L.C{8n}}}, L.C{0n}}], (steps, Unit{}), {==}))
    case 1n:
      K.ff(Made(v, ds, max, s, New.run(1n, j, v, s, fs), j, Act.all{}), L.lin([Ad2.Most(max)], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{0n}, L.P{L.V{0n}, L.C{8n}}}, L.C{1n}}], (steps, Unit{}), {==}))
    case 2n+(+p):
      new.of(p, j, v, ds, max, s, f, fs, found, hm, hf, hx, flat, deep, steps, Ash.shape.run(1n+p, v, s, fs, new.shape(fs, found), L.lin([p], L.C{10n}, L.P{L.C{1n}, L.V{0n}}, [L.F{L.C{12n}, L.P{L.C{2n}, L.V{0n}}}], (some.steps(max, 2n+p, f, ds, flat, steps), Unit{}), {==}), known))
