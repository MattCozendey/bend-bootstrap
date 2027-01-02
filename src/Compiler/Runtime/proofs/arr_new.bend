# arrays: Rt.array.new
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
import ./gc_fits.bend as Ft
import ./arr_spec.bend as A
import ./arr_ops.bend as Ao
import ./arr_get.bend as Ag
import ./arr_num.bend as An
import ./arr_state.bend as As
import ./arr_fill.bend as Af

import ./arr_tree.bend as At
import ./arr_room.bend as Ar
import ./arr_seal.bend as Ase

import ./arr_made.bend as Ad2

import ./arr_copy.bend as Ac
import ./arr_gap.bend as Arg
import ./arr_row.bend as Aw
import ./arr_cell.bend as Ace
import ./arr_shape.bend as Ash
import ./arr_mem.bend as Am
import ./arr_els.bend as Ae
import ./arr_look.bend as Al
import ./arr_push.bend as Au
import ./arr_dir.bend as Ad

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
      %L.le.eq(1n+p, k, l, top) : {U32.shln(1, _) == An.Pow(_) : U32}
      e
    case 1n+(+p) Tuple{_, more} Inr{+l}:
      shls.at(p, k, more, M.le.or(p, k), l)

def New.count() -> Nt.Exp:
  Rt.Op1(Nt.Op.num{}, Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, Sl.Exp.u32(1), Rt.L(0n)})

def count.at(s: Nt.State, +k: Nat, +v: Nt.Wd, +tw: Nt.Wd, +deep: Sp.Le(k, Nt.Flat.depth())) -> {Nt.State.exp(s, New.count(), [Nt.Wd.nat{k}, v, tw]) == Some{Nt.Wd.num{Nt.Flat.size(k)}} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      An.count.of(U32.shln(1, k), Nt.Flat.size(k), Nt.Wd.none{}, (%Equal.sym(U32, U32.shln(1, k), An.Pow(k), shls.at(23n, k, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))))))))))))))))))), M.le.or(23n, k), deep)) : {U32.to_nat(_) == Nt.Flat.size(k) : Nat}; An.pow.nat(k, deep)), An.size.fits(k, deep))

# The run
# -------

def New.run(+k: Nat, +j: Nat, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Sl.Rt.array.new()}, [Nt.Wd.nat{j}, v], s, fs)

def New.code(+fs: List<&2, Nt.Fun>) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.array.new()}) == Some{Rt.Fun.array.new()} : Maybe<&2, Nt.Fun>}

def New.found(+fs: List<&2, Nt.Fun>) -> Data:
  Sp.And(New.code(fs), Sp.And(Ash.Shape.found(fs), Sp.And(Arg.Room.found(fs), Sp.And(Af.Fill.found(fs), Ase.Seal.found(fs)))))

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

def New.if() -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(5n), Rt.Ret(Nt.Wd.none{}), Nt.Ins.call{Rt.Rt.array.fill(), [Rt.L(1n), New.at(Rt.N(0n)), New.at(Rt.L(3n)), Rt.L(4n)], Rt.Go(Rt.Rt.array.seal(), [New.b(), Rt.L(3n), Rt.L(2n)])})

def New.start() -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(2n), Rt.Ret(Nt.Wd.none{}), Nt.Ins.let{New.count(), Nt.Ins.let{Rt.Shape.width(Rt.L(2n)), Nt.Ins.call{Rt.Rt.array.room(), [Rt.Block.size(Rt.L(4n), Rt.L(3n))], New.if()}}})

def New.ls(+j: Nat, +v: Nt.Wd, +tw: Nt.Wd, +n: Nat, +r: Nat, rest: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  Con{Nt.Wd.nat{j}, Con{v, Con{tw, Con{Nt.Wd.num{n}, Con{Nt.Wd.num{r}, rest}}}}}

def new.head(+q: Nat, +j: Nat, +v: Nt.Wd, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res, found: New.found(fs), +e: {Ash.Shape.run(q, v, s, fs) == Nt.Res.ret{tw, s} : Nt.Res}, h: D.Does(New.start(), q, [Nt.Wd.nat{j}, v, tw], s, fs, o)) -> {New.run(1n+q, j, v, s, fs) == o : Nt.Res}:
  D.fun.run(Rt.Fun.array.new(), q, [Nt.Wd.nat{j}, v], s, fs, o, {\{Tuple: a => _ => a; \{}} : @h2: New.found(fs) -> New.code(fs)}(found), {==}, ([v], (tw, (s, ({\{Nt.State: _ => _ => _ => _ => _ => {==}; \{}} : @s2: Nt.State -> {Nt.State.exps(s2, [Rt.L(1n)], [Nt.Wd.nat{j}, v]) == Some{[v]} : Maybe<&2, List<&2, Nt.Wd>>}}(s), (e, h))))))

def sh.some(t: A.Sh, +b: Nat, +o: Bool) -> {Nt.Exp.test.run(Nt.Test.none{}, Some{A.Sh.word(t, b, o)}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}:
  match t o:
    case A.Sh{_, _, _} True{}:
      {==}
    case A.Sh{_, _, _} False{}:
      {==}

def new.body(+q: Nat, +j: Nat, +v: Nt.Wd, +t: A.Sh, +b0: Nat, +ub: Bool, +n: Nat, +r: Nat, +z: Nat, +s: Nt.State, +x: Nt.Wd, +u: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res,
  a: {Nt.State.exp(s, New.count(), [Nt.Wd.nat{j}, v, A.Sh.word(t, b0, ub)]) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}, c: {Nt.State.exp(s, Rt.Shape.width(Rt.L(2n)), [Nt.Wd.nat{j}, v, A.Sh.word(t, b0, ub), Nt.Wd.num{n}]) == Some{Nt.Wd.num{r}} : Maybe<&2, Nt.Wd>},
  b: {Nt.State.exps(s, [Rt.Block.size(Rt.L(4n), Rt.L(3n))], New.ls(j, v, A.Sh.word(t, b0, ub), n, r, Nil{})) == Some{[Nt.Wd.num{z}]} : Maybe<&2, List<&2, Nt.Wd>>}, room: {Arg.Room.run(q, z, s, fs) == Nt.Res.ret{x, u} : Nt.Res},
  g: D.Does(New.if(), q, New.ls(j, v, A.Sh.word(t, b0, ub), n, r, [x]), u, fs, o)) -> D.Does(New.start(), q, [Nt.Wd.nat{j}, v, A.Sh.word(t, b0, ub)], s, fs, o):
  Inr{(Ar.none.test(s, 2n, A.Sh.word(t, b0, ub), False{}, [Nt.Wd.nat{j}, v, A.Sh.word(t, b0, ub)], {==}, sh.some(t, b0, ub)), (Nt.Wd.num{n}, (a, (Nt.Wd.num{r}, (c, ([Nt.Wd.num{z}], (x, (u, (b, (room, g))))))))))}

def size.at(s: Nt.State, +j: Nat, +v: Nt.Wd, +tw: Nt.Wd, +n: Nat, +r: Nat, +fits: {Nt.Nat.fits(A.Block.size(r, n)) == True{} : Bool}) ->
  {Nt.State.exps(s, [Rt.Block.size(Rt.L(4n), Rt.L(3n))], New.ls(j, v, tw, n, r, Nil{})) == Some{[Nt.Wd.num{A.Block.size(r, n)}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      Ao.cons(Ase.Size.exp(Some{Nt.Wd.num{r}}, Some{Nt.Wd.num{n}}), Nt.Wd.num{A.Block.size(r, n)}, Some{Nil{}}, Nil{}, Ase.size.exp(Some{Nt.Wd.num{r}}, Some{Nt.Wd.num{n}}, r, n, {==}, {==}, fits), {==})

# The whole run
# -------------

def New.tree(+t: A.Sh, +j: Nat, +w: List<&2, Nt.Wd>) -> Sp.Tree:
  At.Tree.all(j, A.Row.tree(t, w))

def new.end(+q: Nat, +t: A.Sh, +b0: Nat, +ub: Bool, +j: Nat, +v: Nt.Wd, +w: List<&2, Nt.Wd>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: New.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +deep: Sp.Le(j, Nt.Flat.depth()), +sh: A.Sh.fine(t), +sc: A.Row.is(A.Sh.r(t), w), +val: Aw.Val(s, v, w),
  +es: {Ash.Shape.run(2n+q, v, s, fs) == Nt.Res.ret{A.Sh.word(t, b0, ub), s} : Nt.Res}, +steps: Sp.Le(Ac.Steps(max), 3n+q), +fits: {Nt.Nat.fits(Ase.Size(t, Nt.Flat.size(j))) == True{} : Bool}, h: Arg.Roomed(ds, max, Ase.Size(t, Nt.Flat.size(j)), s, Arg.Room.run(2n+q, Ase.Size(t, Nt.Flat.size(j)), s, fs))) ->
  Ad2.Tries(ds, max, s, New.run(3n+q, j, v, s, fs), j, New.tree(t, j, w)):
  match h:
    case Tuple{_, Tuple{+u, Tuple{ra, Tuple{mv, Tuple{is0, Inl{e}}}}}}:
      +n = Nt.Flat.size(j)
      +r = A.Sh.r(t)
      +tw = A.Sh.word(t, b0, ub)
      +z = Ase.Size(t, n)
      +r1 = {(%e : {Arg.Room.run(2n+q, z, s, fs) == Nt.Res.ret{_, u} : Nt.Res}; ra) : {Arg.Room.run(2n+q, z, s, fs) == Nt.Res.ret{Nt.Wd.none{}, u} : Nt.Res}}
      Inl{(u, (new.head(2n+q, j, v, tw, s, fs, Nt.Res.ret{Nt.Wd.none{}, u}, found, es, new.body(2n+q, j, v, t, b0, ub, n, r, A.Block.size(r, n), s, Nt.Wd.none{}, u, fs, Nt.Res.ret{Nt.Wd.none{}, u}, count.at(s, j, v, tw, deep), Ac.width.at(2n, t, b0, ub, [Nt.Wd.nat{j}, v, tw, Nt.Wd.num{n}], s, Ac.sh.fits(t, sh), {==}),
        size.at(s, j, v, tw, n, r, fits), r1, Inl{(Ar.none.test(u, 5n, Nt.Wd.none{}, True{}, New.ls(j, v, tw, n, r, [Nt.Wd.none{}]), {==}, {==}), Ar.ret.does(u, 2n+q, Nt.Wd.none{}, New.ls(j, v, tw, n, r, [Nt.Wd.none{}]), fs))})), (mv, is0)))}
    case Tuple{+x, Tuple{+u, Tuple{ra, Tuple{+mv, Tuple{+is0, Inr{Tuple{+b, Tuple{e, Tuple{place, +le}}}}}}}}}:
      +z = Ase.Size(t, Nt.Flat.size(j))
      +r1 = {(%e : {Arg.Room.run(2n+q, z, s, fs) == Nt.Res.ret{_, u} : Nt.Res}; ra) : {Arg.Room.run(2n+q, z, s, fs) == Nt.Res.ret{Nt.Wd.num{b}, u} : Nt.Res}}
      Inr{Ad2.born.gives(ds, max, s, New.run(3n+q, j, v, s, fs), j, New.tree(t, j, w), (+n3 = Nt.Flat.size(j); +r3 = A.Sh.r(t); +f = Nt.State.flat(u); +end = A.Flat.end(f); +tw2 = A.Sh.word(t, b0, ub); +p = Ag.Place(r3, n3, b); +xx = Nat.mul(n3, r3); +few = {Ad2.sh.most(t, sh) : Sp.And(Sp.Le(1n, r3), Sp.Le(r3, 8n))}; +one = {K.p2.fst(Sp.Le(1n, r3), Sp.Le(r3, 8n), few) : Sp.Le(1n, r3)}; +c = As.flat.cap(f, ds, max, hm, is0); +hz = {le : Sp.Le(Nat.add(3n+xx, b), end)}; +mo = {Ad2.end.most(f, ds, max, is0) : Sp.Le(end, Ad2.Most(max))}; +nx = {Ace.mul.up(n3, r3, one) : Sp.Le(n3, xx)}; +sz = {Ft.below(Ase.Size(t, n3), end, c, K.le.trans(Ase.Size(t, n3), Nat.add(Ase.Size(t, n3), b), end, K.le.add(Ase.Size(t, n3), b), le)) : {Nt.Nat.fits(A.Block.size(r3, n3)) == True{} : Bool}}; +fb = {Ft.below(b, end, c, L.le([b, end, xx], [L.F{L.P{L.P{L.C{3n}, L.V{2n}}, L.V{0n}}, L.V{1n}}], L.V{0n}, L.V{1n}, (hz, {==}))) : {Nt.Nat.fits(b) == True{} : Bool}}; +len = {K.p2.fst({List.length(&2, Nt.Wd, w) == r3 : Nat}, A.Row.fine(w), sc) : {List.length(&2, Nt.Wd, w) == r3 : Nat}}; +run = New.run(3n+q, j, v, s, fs); Ac.gives.up(ds, max, s, u, run, run, j, New.tree(t, j, w), mv, {\{Tuple: +flat2 => \{Tuple: +c2 => \{Tuple: +place2 => +hi2 => \{Tuple: +u3 => \{Tuple: +e2 => fd => (+r2 = A.Sh.r(t); +n2 = Nt.Flat.size(j); +es2 = At.Els.all(n2, w); +f2 = Nt.State.flat(u); +lp = {Ac.loop.of(r2, ds, max, Ase.Size(t, n2), b, u, u3, f2, es2, Ac.loop.fit(r2, A.Els.len(es2), n2, b, At.all.len(n2, w)), place2, flat2, fd) : Sp.And(As.Moves(u, u3), Ac.Loop(r2, ds, max, Ase.Size(t, n2), b, f2, Nt.State.flat(u3), es2))}; Ac.gives.up(ds, max, u, u3, Ase.Seal.run(2n+q, b, n2, t, b0, ub, u3, fs), run, j, New.tree(t, j, w), K.p2.fst(As.Moves(u, u3), Ac.Loop(r2, ds, max, Ase.Size(t, n2), b, f2, Nt.State.flat(u3), es2), lp), Ac.loop.seal(q, t, b0, ub, j, es2, New.tree(t, j, w), ds, max, b, u3, f2, Nt.State.flat(u3), fs, new.seal(fs, found), {==}, c2, (sh, (deep, (At.all.len(n2, w), Ad2.all.fine(r2, n2, w, sc)))), hi2, Equal.sym(Sp.Tree, A.Els.tree(t, j, 0n, es2), New.tree(t, j, w), At.tree.all(t, j, n2, w, 0n, L.eq.le(Nat.add(n2, 0n), n2, K.add.zero(n2)))), K.p2.snd(As.Moves(u, u3), Ac.Loop(r2, ds, max, Ase.Size(t, n2), b, f2, Nt.State.flat(u3), es2), lp)), +x3 => i => new.head(2n+q, j, v, tw2, s, fs, x3, found, es, new.body(2n+q, j, v, t, b0, ub, n3, r3, A.Block.size(r3, n3), s, Nt.Wd.num{b}, u, fs, x3, count.at(s, j, v, tw2, deep), Ac.width.at(2n, t, b0, ub, [Nt.Wd.nat{j}, v, tw2, Nt.Wd.num{n3}], s, Ac.sh.fits(t, sh), {==}), size.at(s, j, v, tw2, n3, r3, sz), r1, Inr{(Ar.none.test(u, 5n, Nt.Wd.num{b}, False{}, New.ls(j, v, tw2, n3, r3, [Nt.Wd.num{b}]), {==}, {==}), ([v, Nt.Wd.adr{(3n+b)}, Nt.Wd.adr{p}, Nt.Wd.num{r3}], (Nt.Wd.num{0n}, (u3, ({\{Nt.State: _ => _ => _ => _ => _ => (+p2 = Ag.Place(r3, n3, b); +x1 = Ac.Place.exp(b, r3, 0n); +x2 = Ac.Place.exp(b, r3, n3); +l3 = {[Nt.Wd.num{r3}] : List<&2, Nt.Wd>}; +m2 = {Nt.Wds.cons(x2, Some{l3}) : Maybe<&2, List<&2, Nt.Wd>>}; Ao.cons(Some{v}, v, Nt.Wds.cons(x1, m2), Con{Nt.Wd.adr{3n+b}, Con{Nt.Wd.adr{p2}, l3}}, {==}, Ao.cons(x1, Nt.Wd.adr{3n+b}, m2, Con{Nt.Wd.adr{p2}, l3}, Ac.at.exp(b, r3, 0n, end, c, L.le([b, end, Nat.mul(n3, r3)], [L.F{L.P{L.P{L.C{3n}, L.V{2n}}, L.V{0n}}, L.V{1n}}], L.P{L.C{3n}, L.V{0n}}, L.V{1n}, (le, {==}))), Ao.cons(x2, Nt.Wd.adr{p2}, Some{l3}, l3, Ac.at.exp(b, r3, n3, end, c, L.le([b, end, Nat.mul(n3, r3)], [L.F{L.P{L.P{L.C{3n}, L.V{2n}}, L.V{0n}}, L.V{1n}}], L.P{L.V{2n}, L.P{L.C{3n}, L.V{0n}}}, L.V{1n}, (le, {==}))), {==})))); \{}} : @t2: Nt.State -> {Nt.State.exps(t2, [Rt.L(1n), New.at(Rt.N(0n)), New.at(Rt.L(3n)), Rt.L(4n)], New.ls(j, v, tw2, n3, r3, [Nt.Wd.num{b}])) == Some{[v, Nt.Wd.adr{3n+b}, Nt.Wd.adr{Ag.Place(r3, n3, b)}, Nt.Wd.num{r3}]} : Maybe<&2, List<&2, Nt.Wd>>}}(u), (e2, ([Nt.Wd.adr{b}, Nt.Wd.num{n3}, tw2], ({\{Nt.State: _ => _ => _ => _ => _ => Ao.cons(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{b}), Nt.Wd.adr{b}, Some{[Nt.Wd.num{n3}, tw2]}, [Nt.Wd.num{n3}, tw2], Ac.b.exp(b, fb), {==}); \{}} : @u2: Nt.State -> {Nt.State.exps(u2, [New.b(), Rt.L(3n), Rt.L(2n)], New.ls(j, v, tw2, n3, r3, [Nt.Wd.num{b}, Nt.Wd.num{0n}])) == Some{[Nt.Wd.adr{b}, Nt.Wd.num{n3}, tw2]} : Maybe<&2, List<&2, Nt.Wd>>}}(u3), i))))))))})))); \{}}; \{}}; \{}}; \{}}; \{}} : @+room2: Ac.Copy.room(t, j, ds, max, b, u) -> @h2: Af.Ended(A.Sh.r(t), u, Nt.State.flat(u), At.Els.all(Nt.Flat.size(j), w), 3n+b, Af.Fill.run(2n+q, v, 3n+b, p, r3, u, fs)) -> Ad2.Born(ds, max, u, run, j, New.tree(t, j, w))}((is0, (c, (place, le))), Af.fill.run(2n+q, n3, v, w, 3n+b, p, r3, u, f, fs, new.fill(fs, found), {==}, c, len, one, {==}, L.le([b, end, xx], [L.F{L.P{L.P{L.C{3n}, L.V{2n}}, L.V{0n}}, L.V{1n}}], L.P{L.V{2n}, L.P{L.C{3n}, L.V{0n}}}, L.V{1n}, (hz, {==})), L.le([n3, end, q, Ad2.Most(max), b, r3, xx], [L.F{L.P{L.V{3n}, L.P{L.V{3n}, L.C{8n}}}, L.P{L.C{3n}, L.V{2n}}}, L.F{L.V{1n}, L.V{3n}}, L.F{L.V{1n}, L.V{3n}}, L.F{L.P{L.P{L.C{3n}, L.V{6n}}, L.V{4n}}, L.V{1n}}, L.F{L.P{L.P{L.C{3n}, L.V{6n}}, L.V{4n}}, L.V{1n}}, L.F{L.V{0n}, L.V{6n}}, L.F{L.V{5n}, L.C{8n}}], L.P{L.C{2n}, L.P{L.V{0n}, L.V{5n}}}, L.P{L.C{2n}, L.V{2n}}, (steps, (mo, (mo, (hz, (hz, (nx, (K.p2.snd(Sp.Le(1n, r3), Sp.Le(r3, 8n), few), {==})))))))), Aw.val.moves(s, u, v, w, mv, val))), +x4 => h3 => h3)))}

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
  L.le([Ad2.Most(max), q, A.Flat.end(f)], [L.F{L.P{L.V{0n}, L.P{L.V{0n}, L.C{8n}}}, L.V{1n}}, L.F{L.C{2n}, L.V{2n}}, L.F{L.C{2n}, L.V{2n}}, L.F{L.V{2n}, L.V{0n}}, L.F{L.V{2n}, L.V{0n}}], L.C{12n}, L.V{1n}, (steps, (a, (a, (mo, (mo, {==}))))))

# LAW: 2^j elements that are v, or none: there is no memory for them, or v is no element
def new.run(q: Nat, +j: Nat, +v: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: New.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +deep: Sp.Le(j, Nt.Flat.depth()), +known: Ash.Known(s, v), +steps: Sp.Le(Ac.Steps(max), q)) -> Made(v, ds, max, s, New.run(q, j, v, s, fs), j, Act.all{}):
  match q:
    case 0n:
      K.ff(Made(v, ds, max, s, New.run(0n, j, v, s, fs), j, Act.all{}), L.le([Ad2.Most(max)], [L.F{L.P{L.V{0n}, L.P{L.V{0n}, L.C{8n}}}, L.C{0n}}], L.C{1n}, L.C{0n}, (steps, {==})))
    case 1n:
      K.ff(Made(v, ds, max, s, New.run(1n, j, v, s, fs), j, Act.all{}), L.le([Ad2.Most(max)], [L.F{L.P{L.V{0n}, L.P{L.V{0n}, L.C{8n}}}, L.C{1n}}], L.C{1n}, L.C{0n}, (steps, {==})))
    case 2n:
      K.ff(Made(v, ds, max, s, New.run(2n, j, v, s, fs), j, Act.all{}), L.le([Ad2.Most(max)], [L.F{L.P{L.V{0n}, L.P{L.V{0n}, L.C{8n}}}, L.C{2n}}], L.C{1n}, L.C{0n}, (steps, {==})))
    case 3n+(+p):
      {\{Inl: e => Inl{new.head(2n+p, j, v, Nt.Wd.none{}, s, fs, Nt.Res.ret{Nt.Wd.none{}, s}, found, e, (+ls = {[Nt.Wd.nat{j}, v, Nt.Wd.none{}] : List<&2, Nt.Wd>}; Inl{(Ar.none.test(s, 2n, Nt.Wd.none{}, True{}, ls, {==}, {==}), Ar.ret.does(s, 2n+p, Nt.Wd.none{}, ls, fs))}))}; \{Inr: \{Tuple: +t => \{Tuple: +b0 => \{Tuple: +w => \{Tuple: +e => \{Tuple: +el => \{Tuple: +val => \{Tuple: +sh => +sc => (+z = A.Block.size(A.Sh.r(t), Nt.Flat.size(j)); +ask = Ad2.ask(t, j, sh, deep); Inr{(t, (w, ((el, sc), new.end(p, t, b0, Nt.Wd.u(v), j, v, w, ds, max, s, fs, found, hm, deep, sh, sc, val, e, steps, Ft.asked(z, A.Flat.end(f), As.flat.cap(f, ds, max, hm, flat), ask), Arg.room.run(2n+p, z, ds, max, fs, {\{Tuple: _ => \{Tuple: _ => \{Tuple: a2 => _ => a2; \{}}; \{}}; \{}} : @h22: New.found(fs) -> Arg.Room.found(fs)}(found), hm, ask, s, f, hf, hx, flat, Ac.room.steps(1n+p, ds, max, f, flat, steps))))))}); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}} : @+h3: Ash.Shaped(s, v, Ash.Shape.run(2n+p, v, s, fs)) -> Made(v, ds, max, s, New.run(3n+p, j, v, s, fs), j, Act.all{})}(Ash.shape.run(2n+p, v, s, fs, {\{Tuple: _ => \{Tuple: a => _ => a; \{}}; \{}} : @h2: New.found(fs) -> Ash.Shape.found(fs)}(found), L.le([p], [L.F{L.C{12n}, L.P{L.C{3n}, L.V{0n}}}], L.C{10n}, L.P{L.C{2n}, L.V{0n}}, (some.steps(max, 3n+p, f, ds, flat, steps), {==})), known))
