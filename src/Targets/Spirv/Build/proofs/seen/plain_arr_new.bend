# arr_new.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/arr_new.bend as Me0
import ../../../../../Compiler/Runtime/proofs/arr_num.bend as An
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ./plain_arr_shape.bend as Ash0
import ./plain_gc_does.bend as D0
import ./plain_arr_room.bend as Ar0
import ./plain_arr_gap.bend as Arg0
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../../Compiler/Runtime/proofs/arr_seal.bend as Ase
import ./plain_arr_fill.bend as Af0
import ../../../../../Compiler/Runtime/proofs/arr_copy.bend as Ac
import ../../../../../Compiler/Runtime/proofs/arr_get.bend as Ag
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ./plain_arr_seal.bend as Ase0
import ./plain_arr_copy.bend as Ac0
import ../../../../../Compiler/Runtime/proofs/arr_made.bend as Ad2
import ../../../../../Compiler/Runtime/proofs/arr_fill.bend as Af
import ../../../../../Compiler/Runtime/proofs/arr_state.bend as As
import ../../../../../Compiler/Runtime/proofs/arr_tree.bend as At
import ../../../../../Shared/proofs/kit.bend as K
import ./plain_arr_row.bend as Aw0
import ../../../../../Compiler/Runtime/proofs/arr_cell.bend as Ace
import ../../../../../Compiler/Runtime/proofs/arr_gap.bend as Arg
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp

def count.at(+own9: Ow.Own, s: Nt.State, +k: Nat, +v: Nt.Wd, +tw: Nt.Wd, +deep: Sp.Le(k, Nt.Flat.depth())) -> {Gv9.State.exp(own9, s, Me0.New.count(), [Nt.Wd.nat{k}, v, tw]) == Some{Nt.Wd.num{Nt.Flat.size(k)}} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      An.count.of(U32.shln(1, k), Nt.Flat.size(k), Nt.Wd.none{}, Me0.shl(k, deep), An.size.fits(k, deep))

def New.run(+own9: Ow.Own, +k: Nat, +j: Nat, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Sl.Rt.array.new()}, [Nt.Wd.nat{j}, v], s, fs)

def v.at(+own9: Ow.Own, s: Nt.State, +j: Nat, +v: Nt.Wd) -> {Gv9.State.exps(own9, s, [Rt.L(1n)], [Nt.Wd.nat{j}, v]) == Some{[v]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}

def new.head(+own9: Ow.Own, +q: Nat, +j: Nat, +v: Nt.Wd, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res, found: Me0.New.found(fs), +e: {Ash0.Shape.run(own9, q, v, s, fs) == Nt.Res.ret{tw, s} : Nt.Res}, h: D0.Does(own9, Me0.New.start(), q, [Nt.Wd.nat{j}, v, tw], s, fs, o)) -> {New.run(own9, 1n+q, j, v, s, fs) == o : Nt.Res}:
  D0.fun.run(own9, Rt.Fun.array.new(), q, [Nt.Wd.nat{j}, v], s, fs, o, Me0.new.fun(fs, found), {==}, ([v], (tw, (s, (v.at(own9, s, j, v), (e, h))))), {==})

def new.none(+own9: Ow.Own, +q: Nat, +j: Nat, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> D0.Does(own9, Me0.New.start(), q, [Nt.Wd.nat{j}, v, Nt.Wd.none{}], s, fs, Nt.Res.ret{Nt.Wd.none{}, s}):
  +ls = {[Nt.Wd.nat{j}, v, Nt.Wd.none{}] : List<&2, Nt.Wd>}
  Inl{(Ar0.none.test(own9, s, 2n, Nt.Wd.none{}, True{}, ls, {==}, {==}), Ar0.ret.does(own9, s, q, Nt.Wd.none{}, ls, fs))}

def new.body(+own9: Ow.Own, +q: Nat, +j: Nat, +v: Nt.Wd, +t: A.Sh, +b0: Nat, +ub: Bool, +n: Nat, +r: Nat, +z: Nat, +s: Nt.State, +x: Nt.Wd, +u: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res,
  a: {Gv9.State.exp(own9, s, Me0.New.count(), [Nt.Wd.nat{j}, v, A.Sh.word(t, b0, ub)]) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}, c: {Gv9.State.exp(own9, s, Rt.Shape.width(Rt.L(2n)), [Nt.Wd.nat{j}, v, A.Sh.word(t, b0, ub), Nt.Wd.num{n}]) == Some{Nt.Wd.num{r}} : Maybe<&2, Nt.Wd>},
  b: {Gv9.State.exps(own9, s, [Rt.Block.size(Rt.L(4n), Rt.L(3n))], Me0.New.ls(j, v, A.Sh.word(t, b0, ub), n, r, Nil{})) == Some{[Nt.Wd.num{z}]} : Maybe<&2, List<&2, Nt.Wd>>}, room: {Arg0.Room.run(own9, q, z, s, fs) == Nt.Res.ret{x, u} : Nt.Res},
  g: D0.Does(own9, Me0.New.if(), q, Me0.New.ls(j, v, A.Sh.word(t, b0, ub), n, r, [x]), u, fs, o)) -> D0.Does(own9, Me0.New.start(), q, [Nt.Wd.nat{j}, v, A.Sh.word(t, b0, ub)], s, fs, o):
  Inr{(Ar0.none.test(own9, s, 2n, A.Sh.word(t, b0, ub), False{}, [Nt.Wd.nat{j}, v, A.Sh.word(t, b0, ub)], {==}, Me0.sh.some(t, b0, ub)), (Nt.Wd.num{n}, (a, (Nt.Wd.num{r}, (c, ([Nt.Wd.num{z}], (x, (u, (b, (room, g))))))))))}

def size.at(+own9: Ow.Own, s: Nt.State, +j: Nat, +v: Nt.Wd, +tw: Nt.Wd, +n: Nat, +r: Nat, +fits: {Nt.Nat.fits(A.Block.size(r, n)) == True{} : Bool}) ->
  {Gv9.State.exps(own9, s, [Rt.Block.size(Rt.L(4n), Rt.L(3n))], Me0.New.ls(j, v, tw, n, r, Nil{})) == Some{[Nt.Wd.num{A.Block.size(r, n)}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      Ao.cons(Ase.Size.exp(Some{Nt.Wd.num{r}}, Some{Nt.Wd.num{n}}), Nt.Wd.num{A.Block.size(r, n)}, Some{Nil{}}, Nil{}, Ase.size.exp(Some{Nt.Wd.num{r}}, Some{Nt.Wd.num{n}}, r, n, {==}, {==}, fits), {==})

def new.no(+own9: Ow.Own, +q: Nat, +ls: List<&2, Nt.Wd>, +t: Nt.State, +fs: List<&2, Nt.Fun>, +has: {Nt.Wds.get(ls, 5n) == Some{Nt.Wd.none{}} : Maybe<&2, Nt.Wd>}) -> D0.Does(own9, Me0.New.if(), q, ls, t, fs, Nt.Res.ret{Nt.Wd.none{}, t}):
  Inl{(Ar0.none.test(own9, t, 5n, Nt.Wd.none{}, True{}, ls, has, {==}), Ar0.ret.does(own9, t, q, Nt.Wd.none{}, ls, fs))}

def new.yes(+own9: Ow.Own, +q: Nat, +j: Nat, +v: Nt.Wd, +tw: Nt.Wd, +n: Nat, +r: Nat, +b: Nat, +a: Nat, +e: Nat, +t: Nt.State, +u: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res,
  es: {Gv9.State.exps(own9, t, [Rt.L(1n), Me0.New.at(Rt.N(0n)), Me0.New.at(Rt.L(3n)), Rt.L(4n)], Me0.New.ls(j, v, tw, n, r, [Nt.Wd.num{b}])) == Some{[v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}]} : Maybe<&2, List<&2, Nt.Wd>>},
  fill: {Af0.Fill.run(own9, q, v, a, e, r, t, fs) == Nt.Res.ret{Nt.Wd.num{0n}, u} : Nt.Res}, e2: {Gv9.State.exps(own9, u, [Me0.New.b(), Rt.L(3n), Rt.L(2n)], Me0.New.ls(j, v, tw, n, r, [Nt.Wd.num{b}, Nt.Wd.num{0n}])) == Some{[Nt.Wd.adr{b}, Nt.Wd.num{n}, tw]} : Maybe<&2, List<&2, Nt.Wd>>},
  h: {Sp0.Fn.run(own9, q, Nt.Fn.rt{Rt.Rt.array.seal()}, [Nt.Wd.adr{b}, Nt.Wd.num{n}, tw], u, fs) == o : Nt.Res}) -> D0.Does(own9, Me0.New.if(), q, Me0.New.ls(j, v, tw, n, r, [Nt.Wd.num{b}]), t, fs, o):
  Inr{(Ar0.none.test(own9, t, 5n, Nt.Wd.num{b}, False{}, Me0.New.ls(j, v, tw, n, r, [Nt.Wd.num{b}]), {==}, {==}), ([v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], (Nt.Wd.num{0n}, (u, (es, (fill, ([Nt.Wd.adr{b}, Nt.Wd.num{n}, tw], (e2, h))))))))}

def seal.args(+own9: Ow.Own, u: Nt.State, +j: Nat, +v: Nt.Wd, +tw: Nt.Wd, +n: Nat, +r: Nat, +b: Nat, +fb: {Nt.Nat.fits(b) == True{} : Bool}) ->
  {Gv9.State.exps(own9, u, [Me0.New.b(), Rt.L(3n), Rt.L(2n)], Me0.New.ls(j, v, tw, n, r, [Nt.Wd.num{b}, Nt.Wd.num{0n}])) == Some{[Nt.Wd.adr{b}, Nt.Wd.num{n}, tw]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.cons(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{b}), Nt.Wd.adr{b}, Some{[Nt.Wd.num{n}, tw]}, [Nt.Wd.num{n}, tw], Ac.b.exp(b, fb), {==})

def fill.args(+own9: Ow.Own, t: Nt.State, +j: Nat, +v: Nt.Wd, +tw: Nt.Wd, +n: Nat, +r: Nat, +b: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +hi: Sp.Le(Nat.add(A.Block.size(r, n), b), end)) ->
  {Gv9.State.exps(own9, t, [Rt.L(1n), Me0.New.at(Rt.N(0n)), Me0.New.at(Rt.L(3n)), Rt.L(4n)], Me0.New.ls(j, v, tw, n, r, [Nt.Wd.num{b}])) == Some{[v, Nt.Wd.adr{3n+b}, Nt.Wd.adr{Ag.Place(r, n, b)}, Nt.Wd.num{r}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match t:
    case Nt.State{_, _, _, _, _}:
      +p = Ag.Place(r, n, b)
      +x1 = Ac.Place.exp(b, r, 0n)
      +x2 = Ac.Place.exp(b, r, n)
      +l3 = {[Nt.Wd.num{r}] : List<&2, Nt.Wd>}
      +m2 = {Nt.Wds.cons(x2, Some{l3}) : Maybe<&2, List<&2, Nt.Wd>>}
      Ao.cons(Some{v}, v, Nt.Wds.cons(x1, m2), Con{Nt.Wd.adr{3n+b}, Con{Nt.Wd.adr{p}, l3}}, {==},
        Ao.cons(x1, Nt.Wd.adr{3n+b}, m2, Con{Nt.Wd.adr{p}, l3}, Ac.at.exp(b, r, 0n, end, c, L.le.skip(3n, Nat.mul(n, r), b, end, hi)),
          Ao.cons(x2, Nt.Wd.adr{p}, Some{l3}, l3, Ac.at.exp(b, r, n, end, c, L.le.slide(3n, Nat.mul(n, r), b, end, hi)), {==})))

def new.last(+own9: Ow.Own, +q: Nat, +t: A.Sh, +b0: Nat, +ub: Bool, +j: Nat, +w: List<&2, Nt.Wd>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Me0.New.found(fs), +o: Nt.Res, +ra: Nt.Res, +deep: Sp.Le(j, Nt.Flat.depth()), +sh: A.Sh.fine(t), +sc: A.Row.is(A.Sh.r(t), w), +b: Nat, +room: Ac.Copy.room(t, j, ds, max, b, s),
  h: Af.Ended(A.Sh.r(t), s, Nt.State.flat(s), At.Els.all(Nt.Flat.size(j), w), 3n+b, ra),
  g: @+u: Nt.State -> @+x: Nt.Res -> {ra == Nt.Res.ret{Nt.Wd.num{0n}, u} : Nt.Res} -> {Ase0.Seal.run(own9, 2n+q, b, Nt.Flat.size(j), t, b0, ub, u, fs) == x : Nt.Res} -> {o == x : Nt.Res}) -> Ad2.Born(ds, max, s, o, j, Me0.New.tree(t, j, w)):
  (+flat, (+c, (+place, +hi))) = room
  (+u, (+e, fd)) = h
  +r = A.Sh.r(t)
  +n = Nt.Flat.size(j)
  +es = At.Els.all(n, w)
  +f = Nt.State.flat(s)
  +lp = {Ac.loop.of(r, ds, max, Ase.Size(t, n), b, s, u, f, es, Ac.loop.fit(r, A.Els.len(es), n, b, At.all.len(n, w)), place, flat, fd) : Sp.And(As.Moves(s, u), Ac.Loop(r, ds, max, Ase.Size(t, n), b, f, Nt.State.flat(u), es))}
  Ac.gives.up(ds, max, s, u, Ase0.Seal.run(own9, 2n+q, b, n, t, b0, ub, u, fs), o, j, Me0.New.tree(t, j, w), L.fst(As.Moves(s, u), Ac.Loop(r, ds, max, Ase.Size(t, n), b, f, Nt.State.flat(u), es), lp),
    Ac0.loop.seal(own9, q, t, b0, ub, j, es, Me0.New.tree(t, j, w), ds, max, b, u, f, Nt.State.flat(u), fs, Me0.new.seal(fs, found), {==}, c, (sh, (deep, (At.all.len(n, w), Ad2.all.fine(r, n, w, sc)))), hi,
      Equal.sym(Sp.Tree, A.Els.tree(t, j, 0n, es), Me0.New.tree(t, j, w), At.tree.all(t, j, n, w, 0n, L.le.eq(Nat.add(n, 0n), n, K.add.zero(n)))), L.snd(As.Moves(s, u), Ac.Loop(r, ds, max, Ase.Size(t, n), b, f, Nt.State.flat(u), es), lp)),
    +x => i => g(u, x, e, i))

def new.some(+own9: Ow.Own, +q: Nat, +t: A.Sh, +b0: Nat, +ub: Bool, +j: Nat, +v: Nt.Wd, +w: List<&2, Nt.Wd>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +u: Nt.State, +fs: List<&2, Nt.Fun>, +found: Me0.New.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +deep: Sp.Le(j, Nt.Flat.depth()), +sh: A.Sh.fine(t), +sc: A.Row.is(A.Sh.r(t), w), +val: Aw0.Val(own9, s, v, w),
  +es: {Ash0.Shape.run(own9, 2n+q, v, s, fs) == Nt.Res.ret{A.Sh.word(t, b0, ub), s} : Nt.Res}, +flat: A.Flat.is(Nt.State.flat(u), ds, max), +b: Nat, +place: Af.Place(ds, Nt.Flat.ws(Nt.State.flat(u)), Ase.Size(t, Nt.Flat.size(j)), b), +hi: Sp.Le(Nat.add(Ase.Size(t, Nt.Flat.size(j)), b), A.Flat.end(Nt.State.flat(u))), +steps: Sp.Le(Ac.Steps(max), 3n+q),
  +room: {Arg0.Room.run(own9, 2n+q, Ase.Size(t, Nt.Flat.size(j)), s, fs) == Nt.Res.ret{Nt.Wd.num{b}, u} : Nt.Res}, +mv: As.Moves(s, u)) -> Ad2.Born(ds, max, s, New.run(own9, 3n+q, j, v, s, fs), j, Me0.New.tree(t, j, w)):
  +n = Nt.Flat.size(j)
  +r = A.Sh.r(t)
  +f = Nt.State.flat(u)
  +end = A.Flat.end(f)
  +tw = A.Sh.word(t, b0, ub)
  +p = Ag.Place(r, n, b)
  +xx = Nat.mul(n, r)
  +few = {Ad2.sh.most(t, sh) : Sp.And(Sp.Le(1n, r), Sp.Le(r, 8n))}
  +one = {L.fst(Sp.Le(1n, r), Sp.Le(r, 8n), few) : Sp.Le(1n, r)}
  +c = As.flat.cap(f, ds, max, hm, flat)
  +hz = {hi : Sp.Le(Nat.add(3n+xx, b), end)}
  +mo = {Ad2.end.most(f, ds, max, flat) : Sp.Le(end, Ad2.Most(max))}
  +nx = {Ace.mul.up(n, r, one) : Sp.Le(n, xx)}
  +sz = {Ft.below(Ase.Size(t, n), end, c, K.le.trans(Ase.Size(t, n), Nat.add(Ase.Size(t, n), b), end, K.le.add(Ase.Size(t, n), b), hi)) : {Nt.Nat.fits(A.Block.size(r, n)) == True{} : Bool}}
  +fb = {Ft.below(b, end, c, L.le.skip(0n, 3n+xx, b, end, hz)) : {Nt.Nat.fits(b) == True{} : Bool}}
  +len = {L.fst({List.length(&2, Nt.Wd, w) == r : Nat}, A.Row.fine(w), sc) : {List.length(&2, Nt.Wd, w) == r : Nat}}
  +run = New.run(own9, 3n+q, j, v, s, fs)
  Ac.gives.up(ds, max, s, u, run, run, j, Me0.New.tree(t, j, w), mv,
    new.last(own9, q, t, b0, ub, j, w, ds, max, u, fs, found, run, Af0.Fill.run(own9, 2n+q, v, 3n+b, p, r, u, fs), deep, sh, sc, b, (flat, (c, (place, hi))),
      Af0.fill.run(own9, 2n+q, n, v, w, 3n+b, p, r, u, f, fs, Me0.new.fill(fs, found), {==}, c, len, one, {==}, L.le.slide(3n, xx, b, end, hz),
        L.lin([n, end, q, Ad2.Most(max), b, r, xx], L.P{L.C{2n}, L.P{L.V{0n}, L.V{5n}}}, L.P{L.C{2n}, L.V{2n}}, [L.F{L.P{L.V{3n}, L.P{L.V{3n}, L.C{8n}}}, L.P{L.C{3n}, L.V{2n}}}, L.F{L.V{1n}, L.V{3n}}, L.F{L.V{1n}, L.V{3n}}, L.F{L.P{L.P{L.C{3n}, L.V{6n}}, L.V{4n}}, L.V{1n}}, L.F{L.P{L.P{L.C{3n}, L.V{6n}}, L.V{4n}}, L.V{1n}}, L.F{L.V{0n}, L.V{6n}}, L.F{L.V{5n}, L.C{8n}}], (steps, (mo, (mo, (hz, (hz, (nx, (L.snd(Sp.Le(1n, r), Sp.Le(r, 8n), few), Unit{}))))))), {==}), Aw0.val.moves(own9, s, u, v, w, mv, val)),
      +u1 => +x => ra => h => new.head(own9, 2n+q, j, v, tw, s, fs, x, found, es, new.body(own9, 2n+q, j, v, t, b0, ub, n, r, A.Block.size(r, n), s, Nt.Wd.num{b}, u, fs, x, count.at(own9, s, j, v, tw, deep), Ac0.width.at(own9, 2n, t, b0, ub, [Nt.Wd.nat{j}, v, tw, Nt.Wd.num{n}], s, Ac.sh.fits(t, sh), {==}),
        size.at(own9, s, j, v, tw, n, r, sz), room, new.yes(own9, 2n+q, j, v, tw, n, r, b, 3n+b, p, u, u1, fs, x, fill.args(own9, u, j, v, tw, n, r, b, end, c, hi), ra, seal.args(own9, u1, j, v, tw, n, r, b, fb), h)))),
    +x => h => h)

def new.end(+own9: Ow.Own, +q: Nat, +t: A.Sh, +b0: Nat, +ub: Bool, +j: Nat, +v: Nt.Wd, +w: List<&2, Nt.Wd>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Me0.New.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +deep: Sp.Le(j, Nt.Flat.depth()), +sh: A.Sh.fine(t), +sc: A.Row.is(A.Sh.r(t), w), +val: Aw0.Val(own9, s, v, w),
  +es: {Ash0.Shape.run(own9, 2n+q, v, s, fs) == Nt.Res.ret{A.Sh.word(t, b0, ub), s} : Nt.Res}, +steps: Sp.Le(Ac.Steps(max), 3n+q), +fits: {Nt.Nat.fits(Ase.Size(t, Nt.Flat.size(j))) == True{} : Bool}, h: Arg.Roomed(ds, max, Ase.Size(t, Nt.Flat.size(j)), s, Arg0.Room.run(own9, 2n+q, Ase.Size(t, Nt.Flat.size(j)), s, fs))) ->
  Ad2.Tries(ds, max, s, New.run(own9, 3n+q, j, v, s, fs), j, Me0.New.tree(t, j, w)):
  match h:
    case Tuple{+x, Tuple{+u, Tuple{ra, Tuple{mv, Tuple{is0, Inl{e}}}}}}:
      +n = Nt.Flat.size(j)
      +r = A.Sh.r(t)
      +tw = A.Sh.word(t, b0, ub)
      +z = Ase.Size(t, n)
      +r1 = {(%e : {Arg0.Room.run(own9, 2n+q, z, s, fs) == Nt.Res.ret{_, u} : Nt.Res}; ra) : {Arg0.Room.run(own9, 2n+q, z, s, fs) == Nt.Res.ret{Nt.Wd.none{}, u} : Nt.Res}}
      Inl{(u, (new.head(own9, 2n+q, j, v, tw, s, fs, Nt.Res.ret{Nt.Wd.none{}, u}, found, es, new.body(own9, 2n+q, j, v, t, b0, ub, n, r, A.Block.size(r, n), s, Nt.Wd.none{}, u, fs, Nt.Res.ret{Nt.Wd.none{}, u}, count.at(own9, s, j, v, tw, deep), Ac0.width.at(own9, 2n, t, b0, ub, [Nt.Wd.nat{j}, v, tw, Nt.Wd.num{n}], s, Ac.sh.fits(t, sh), {==}),
        size.at(own9, s, j, v, tw, n, r, fits), r1, new.no(own9, 2n+q, Me0.New.ls(j, v, tw, n, r, [Nt.Wd.none{}]), u, fs, {==}))), (mv, is0)))}
    case Tuple{+x, Tuple{+u, Tuple{ra, Tuple{+mv, Tuple{is0, Inr{Tuple{+b, Tuple{e, Tuple{place, le}}}}}}}}}:
      +z = Ase.Size(t, Nt.Flat.size(j))
      +r1 = {(%e : {Arg0.Room.run(own9, 2n+q, z, s, fs) == Nt.Res.ret{_, u} : Nt.Res}; ra) : {Arg0.Room.run(own9, 2n+q, z, s, fs) == Nt.Res.ret{Nt.Wd.num{b}, u} : Nt.Res}}
      Inr{Ad2.born.gives(ds, max, s, New.run(own9, 3n+q, j, v, s, fs), j, Me0.New.tree(t, j, w), new.some(own9, q, t, b0, ub, j, v, w, ds, max, s, u, fs, found, hm, deep, sh, sc, val, es, is0, b, place, le, steps, r1, mv))}

def Made(+own9: Ow.Own, +v: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +o: Nt.Res, +k: Nat, +m: Me0.Act) -> Data:
  Sp.Alt({o == Nt.Res.ret{Nt.Wd.none{}, s} : Nt.Res}, Hp.Ex(A.Sh, t => Hp.Ex(List<&2, Nt.Wd>, w => Sp.And(Sp.And(Ash0.Elem(own9, s, v, t, w), A.Row.is(A.Sh.r(t), w)), Ad2.Tries(ds, max, s, o, k, Me0.Act.tree(m, k, A.Row.tree(t, w)))))))

def new.of(+own9: Ow.Own, +q: Nat, +j: Nat, +v: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.New.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +deep: Sp.Le(j, Nt.Flat.depth()),
  +steps: Sp.Le(Ac.Steps(max), 3n+q), +h: Ash0.Shaped(own9, s, v, Ash0.Shape.run(own9, 2n+q, v, s, fs))) -> Made(own9, v, ds, max, s, New.run(own9, 3n+q, j, v, s, fs), j, Me0.Act.all{}):
  match h:
    case Inl{e}:
      Inl{new.head(own9, 2n+q, j, v, Nt.Wd.none{}, s, fs, Nt.Res.ret{Nt.Wd.none{}, s}, found, e, new.none(own9, 2n+q, j, v, s, fs))}
    case Inr{Tuple{+t, Tuple{+b0, Tuple{+w, Tuple{+e, Tuple{+el, Tuple{+val, Tuple{+sh, +sc}}}}}}}}:
      +z = A.Block.size(A.Sh.r(t), Nt.Flat.size(j))
      +ask = Ad2.ask(t, j, sh, deep)
      Inr{(t, (w, ((el, sc), new.end(own9, q, t, b0, Nt.Wd.u(v), j, v, w, ds, max, s, fs, found, hm, deep, sh, sc, val, e, steps, Ft.asked(z, A.Flat.end(f), As.flat.cap(f, ds, max, hm, flat), ask),
        Arg0.room.run(own9, 2n+q, z, ds, max, fs, Me0.new.room(fs, found), hm, ask, s, f, hf, hx, flat,
          Ac.room.steps(1n+q, ds, max, f, flat, steps))))))}

def new.run(+own9: Ow.Own, q: Nat, +j: Nat, +v: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.New.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +deep: Sp.Le(j, Nt.Flat.depth()), +known: Ash0.Known(own9, s, v), +steps: Sp.Le(Ac.Steps(max), q)) -> Made(own9, v, ds, max, s, New.run(own9, q, j, v, s, fs), j, Me0.Act.all{}):
  match q:
    case 0n:
      K.ff(Made(own9, v, ds, max, s, New.run(own9, 0n, j, v, s, fs), j, Me0.Act.all{}), L.lin([Ad2.Most(max)], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{0n}, L.P{L.V{0n}, L.C{8n}}}, L.C{0n}}], (steps, Unit{}), {==}))
    case 1n:
      K.ff(Made(own9, v, ds, max, s, New.run(own9, 1n, j, v, s, fs), j, Me0.Act.all{}), L.lin([Ad2.Most(max)], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{0n}, L.P{L.V{0n}, L.C{8n}}}, L.C{1n}}], (steps, Unit{}), {==}))
    case 2n:
      K.ff(Made(own9, v, ds, max, s, New.run(own9, 2n, j, v, s, fs), j, Me0.Act.all{}), L.lin([Ad2.Most(max)], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{0n}, L.P{L.V{0n}, L.C{8n}}}, L.C{2n}}], (steps, Unit{}), {==}))
    case 3n+(+p):
      new.of(own9, p, j, v, ds, max, s, f, fs, found, hm, hf, hx, flat, deep, steps, Ash0.shape.run(own9, 2n+p, v, s, fs, Me0.new.shape(fs, found), L.lin([p], L.C{10n}, L.P{L.C{2n}, L.V{0n}}, [L.F{L.C{12n}, L.P{L.C{3n}, L.V{0n}}}], (Me0.some.steps(max, 3n+p, f, ds, flat, steps), Unit{}), {==}), known))
