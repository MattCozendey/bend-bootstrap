# arr_copy.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/arr_copy.bend as Me0
import ./plain_arr_seal.bend as Ase0
import ./plain_arr_made.bend as Ad20
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/arr_made.bend as Ad2
import ../../../../../Compiler/Runtime/proofs/arr_seal.bend as Ase
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../../Compiler/Runtime/proofs/arr_num.bend as An
import ./plain_arr_gap.bend as Arg0
import ./plain_gc_does.bend as D0
import ../../../../../Compiler/Runtime/proofs/gc_does.bend as D
import ./plain_arr_room.bend as Ar0
import ./plain_arr_row.bend as Aw0
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/arr_get.bend as Ag
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/arr_state.bend as As
import ../../../../../Compiler/Runtime/proofs/arr_tree.bend as At
import ../../../../../Compiler/Runtime/proofs/arr_push.bend as Au
import ../../../../../Compiler/Runtime/proofs/arr_row.bend as Aw
import ../../../../../Compiler/Runtime/proofs/arr_fill.bend as Af
import ./plain_arr_fill.bend as Af0
import ../../../../../Compiler/Runtime/proofs/arr_cell.bend as Ac
import ../../../../../Compiler/Runtime/proofs/arr_gap.bend as Arg

def loop.seal(+own9: Ow.Own, +q: Nat, +t: A.Sh, +b0: Nat, +o: Bool, +k: Nat, +es: List<&2, A.Row()>, +z: Sp.Tree, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +s: Nt.State, +f: Nt.Wd, +g: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Ase.Seal.found(fs), +hg: {Nt.State.flat(s) == g : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  fresh: Ase.Fresh(t, k, es), +hi: Sp.Le(Nat.add(Ase.Size(t, Nt.Flat.size(k)), b), A.Flat.end(f)), ez: {z == A.Els.tree(t, k, 0n, es) : Sp.Tree}, h: Me0.Loop(A.Sh.r(t), ds, max, Ase.Size(t, Nt.Flat.size(k)), b, f, g, es)) -> Ad2.Born(ds, max, s, Ase0.Seal.run(own9, 2n+q, b, Nt.Flat.size(k), t, b0, o, s, fs), k, z):
  (+flat, (+e, (place, els))) = h
  +e2 = Equal.sym(Nat, A.Flat.end(g), A.Flat.end(f), e)
  Ad20.seal.born(own9, q, t, b0, o, k, es, z, ds, max, s, g, b, fs, found, hg, (%e2 : Ft.Cap(Sp.Pages.most(), _); c), flat, place, fresh, els, (%e2 : Sp.Le(Nat.add(Ase.Size(t, Nt.Flat.size(k)), b), _); hi), ez)

def Copy.run(+own9: Ow.Own, +k: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.array.copy()}, [w, Nt.Wd.num{i}, v, tw], s, fs)

def size.at(+own9: Ow.Own, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +tw: Nt.Wd, +n: Nat, +r: Nat, s: Nt.State, +fits: {Nt.Nat.fits(A.Block.size(r, n)) == True{} : Bool}) ->
  {Gv9.State.exps(own9, s, [Rt.Block.size(Rt.L(5n), Rt.L(4n))], Me0.Copy.ls(w, i, v, tw, n, r, Nil{})) == Some{[Nt.Wd.num{A.Block.size(r, n)}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      Ao.cons(Ase.Size.exp(Some{Nt.Wd.num{r}}, Some{Nt.Wd.num{n}}), Nt.Wd.num{A.Block.size(r, n)}, Some{Nil{}}, Nil{}, Ase.size.exp(Some{Nt.Wd.num{r}}, Some{Nt.Wd.num{n}}, r, n, {==}, {==}, fits), {==})

def count.at(+own9: Ow.Own, +a: Nat, +s0: Nat, +k: Nat, +ou: Bool, +ls: List<&2, Nt.Wd>, s: Nt.State, +deep: Sp.Le(k, Nt.Flat.depth())) -> {Gv9.State.exp(own9, s, Rt.Block.count(Rt.L(0n)), Con{Nt.Wd.arr{a, s0, k, ou}, ls}) == Some{Nt.Wd.num{Nt.Flat.size(k)}} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      An.count(a, s0, k, ou, Nt.Wd.none{}, Nt.Wd.none{}, deep)

def width.at(+own9: Ow.Own, +j: Nat, +t: A.Sh, +b0: Nat, +o: Bool, +ls: List<&2, Nt.Wd>, s: Nt.State, +fr: {Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool}, +has: {Nt.Wds.get(ls, j) == Some{A.Sh.word(t, b0, o)} : Maybe<&2, Nt.Wd>}) -> {Gv9.State.exp(own9, s, Rt.Shape.width(Rt.L(j)), ls) == Some{Nt.Wd.num{A.Sh.r(t)}} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, j), Some{A.Sh.word(t, b0, o)}, has) : {Nt.Exp.op.run(Nt.Op.size{}, Some{Nt.Wd.none{}}, _) == Some{Nt.Wd.num{A.Sh.r(t)}} : Maybe<&2, Nt.Wd>}
      Ase.sh.size(t, b0, o, fr)

def copy.does(+own9: Ow.Own, +q: Nat, +w: Nt.Wd, +i: Nat, +n: Nat, +r: Nat, +z: Nat, +v: Nt.Wd, +tw: Nt.Wd, +s: Nt.State, +x: Nt.Wd, +t: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res, a: {Gv9.State.exp(own9, s, Rt.Block.count(Rt.L(0n)), [w, Nt.Wd.num{i}, v, tw]) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>},
  c: {Gv9.State.exp(own9, s, Rt.Shape.width(Rt.L(3n)), [w, Nt.Wd.num{i}, v, tw, Nt.Wd.num{n}]) == Some{Nt.Wd.num{r}} : Maybe<&2, Nt.Wd>}, b: {Gv9.State.exps(own9, s, [Rt.Block.size(Rt.L(5n), Rt.L(4n))], Me0.Copy.ls(w, i, v, tw, n, r, Nil{})) == Some{[Nt.Wd.num{z}]} : Maybe<&2, List<&2, Nt.Wd>>},
  room: {Arg0.Room.run(own9, q, z, s, fs) == Nt.Res.ret{x, t} : Nt.Res}, g: D0.Does(own9, Me0.Copy.if(), q, Me0.Copy.ls(w, i, v, tw, n, r, [x]), t, fs, o)) -> D0.Does(own9, D.Fun.body(Rt.Fun.array.copy()), q, [w, Nt.Wd.num{i}, v, tw], s, fs, o):
  (Nt.Wd.num{n}, (a, (Nt.Wd.num{r}, (c, ([Nt.Wd.num{z}], (x, (t, (b, (room, g)))))))))

def copy.head(+own9: Ow.Own, +q: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res, found: Me0.Copy.found(fs), h: D0.Does(own9, D.Fun.body(Rt.Fun.array.copy()), q, [w, Nt.Wd.num{i}, v, tw], s, fs, o)) -> {Copy.run(own9, 1n+q, w, i, v, tw, s, fs) == o : Nt.Res}:
  D0.fun.run(own9, Rt.Fun.array.copy(), q, [w, Nt.Wd.num{i}, v, tw], s, fs, o, Me0.copy.fun(fs, found), {==}, h, {==})

def copy.no(+own9: Ow.Own, +q: Nat, +ls: List<&2, Nt.Wd>, +t: Nt.State, +fs: List<&2, Nt.Fun>, +has: {Nt.Wds.get(ls, 6n) == Some{Nt.Wd.none{}} : Maybe<&2, Nt.Wd>}) -> D0.Does(own9, Me0.Copy.if(), q, ls, t, fs, Nt.Res.ret{Nt.Wd.none{}, t}):
  Inl{(Ar0.none.test(own9, t, 6n, Nt.Wd.none{}, True{}, ls, has, {==}), Ar0.ret.does(own9, t, q, Nt.Wd.none{}, ls, fs))}

def copy.yes(+own9: Ow.Own, +q: Nat, +ls: List<&2, Nt.Wd>, +b: Nat, +t: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res, +has: {Nt.Wds.get(ls, 6n) == Some{Nt.Wd.num{b}} : Maybe<&2, Nt.Wd>}, h: D0.Does(own9, Me0.Copy.rest(), q, ls, t, fs, o)) -> D0.Does(own9, Me0.Copy.if(), q, ls, t, fs, o):
  Inr{(Ar0.none.test(own9, t, 6n, Nt.Wd.num{b}, False{}, ls, has, {==}), h)}

def rest.does(+own9: Ow.Own, +q: Nat, +w: Nt.Wd, +i: Nat, +n: Nat, +r: Nat, +b: Nat, +a: Nat, +v: Nt.Wd, +tw: Nt.Wd, +t: Nt.State, +u: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res,
  es: {Gv9.State.exps(own9, t, [Rt.L(0n), Rt.N(0n), Rt.L(4n), Me0.Copy.at(Rt.N(0n)), Rt.L(3n)], Me0.Copy.ls(w, i, v, tw, n, r, [Nt.Wd.num{b}])) == Some{[w, Nt.Wd.num{0n}, Nt.Wd.num{n}, Nt.Wd.adr{a}, tw]} : Maybe<&2, List<&2, Nt.Wd>>},
  all: {Sp0.Fn.run(own9, q, Nt.Fn.rt{Rt.Rt.array.all()}, [w, Nt.Wd.num{0n}, Nt.Wd.num{n}, Nt.Wd.adr{a}, tw], t, fs) == Nt.Res.ret{Nt.Wd.num{0n}, u} : Nt.Res},
  h: D0.Does(own9, Me0.Copy.tail(), q, Me0.Copy.ls(w, i, v, tw, n, r, [Nt.Wd.num{b}, Nt.Wd.num{0n}]), u, fs, o)) -> D0.Does(own9, Me0.Copy.rest(), q, Me0.Copy.ls(w, i, v, tw, n, r, [Nt.Wd.num{b}]), t, fs, o):
  ([w, Nt.Wd.num{0n}, Nt.Wd.num{n}, Nt.Wd.adr{a}, tw], (Nt.Wd.num{0n}, (u, (es, (all, h)))))

def tail.put(+own9: Ow.Own, +q: Nat, +w: Nt.Wd, +i: Nat, +n: Nat, +r: Nat, +b: Nat, +x: Nat, +v: Nt.Wd, +tw: Nt.Wd, +u: Nt.State, +u2: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res,
  some: {Gv9.State.test(own9, u, Nt.Test.none{}, Rt.L(2n), Sl.Exp.any(), Me0.Copy.ls(w, i, v, tw, n, r, [Nt.Wd.num{b}, Nt.Wd.num{0n}])) == Some{False{}} : Maybe<&2, Bool>},
  e1: {Gv9.State.exps(own9, u, [Rt.L(2n), Me0.Copy.at(Rt.L(1n)), Rt.N(0n), Rt.L(5n)], Me0.Copy.ls(w, i, v, tw, n, r, [Nt.Wd.num{b}, Nt.Wd.num{0n}])) == Some{[v, Nt.Wd.adr{x}, Nt.Wd.num{0n}, Nt.Wd.num{r}]} : Maybe<&2, List<&2, Nt.Wd>>},
  put: {Aw0.Set.run(own9, q, v, x, 0n, r, u, fs) == Nt.Res.ret{Nt.Wd.num{0n}, u2} : Nt.Res},
  e2: {Gv9.State.exps(own9, u2, [Me0.Copy.b(), Rt.L(4n), Rt.L(3n)], Me0.Copy.ls(w, i, v, tw, n, r, [Nt.Wd.num{b}, Nt.Wd.num{0n}, Nt.Wd.num{0n}])) == Some{[Nt.Wd.adr{b}, Nt.Wd.num{n}, tw]} : Maybe<&2, List<&2, Nt.Wd>>},
  h: {Sp0.Fn.run(own9, q, Nt.Fn.rt{Rt.Rt.array.seal()}, [Nt.Wd.adr{b}, Nt.Wd.num{n}, tw], u2, fs) == o : Nt.Res}) -> D0.Does(own9, Me0.Copy.tail(), q, Me0.Copy.ls(w, i, v, tw, n, r, [Nt.Wd.num{b}, Nt.Wd.num{0n}]), u, fs, o):
  Inr{(some, ([v, Nt.Wd.adr{x}, Nt.Wd.num{0n}, Nt.Wd.num{r}], (Nt.Wd.num{0n}, (u2, (e1, (put, ([Nt.Wd.adr{b}, Nt.Wd.num{n}, tw], (e2, h))))))))}

def tail.none(+own9: Ow.Own, +q: Nat, +w: Nt.Wd, +i: Nat, +n: Nat, +r: Nat, +b: Nat, +v: Nt.Wd, +tw: Nt.Wd, +u: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res,
  none: {Gv9.State.test(own9, u, Nt.Test.none{}, Rt.L(2n), Sl.Exp.any(), Me0.Copy.ls(w, i, v, tw, n, r, [Nt.Wd.num{b}, Nt.Wd.num{0n}])) == Some{True{}} : Maybe<&2, Bool>},
  e2: {Gv9.State.exps(own9, u, [Me0.Copy.b(), Rt.L(4n), Rt.L(3n)], Me0.Copy.ls(w, i, v, tw, n, r, [Nt.Wd.num{b}, Nt.Wd.num{0n}])) == Some{[Nt.Wd.adr{b}, Nt.Wd.num{n}, tw]} : Maybe<&2, List<&2, Nt.Wd>>},
  h: {Sp0.Fn.run(own9, q, Nt.Fn.rt{Rt.Rt.array.seal()}, [Nt.Wd.adr{b}, Nt.Wd.num{n}, tw], u, fs) == o : Nt.Res}) -> D0.Does(own9, Me0.Copy.tail(), q, Me0.Copy.ls(w, i, v, tw, n, r, [Nt.Wd.num{b}, Nt.Wd.num{0n}]), u, fs, o):
  Inl{(none, ([Nt.Wd.adr{b}, Nt.Wd.num{n}, tw], (e2, h)))}

def all.args(+own9: Ow.Own, t: Nt.State, +w: Nt.Wd, +i: Nat, +n: Nat, +r: Nat, +b: Nat, +v: Nt.Wd, +tw: Nt.Wd, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +hi: Sp.Le(Nat.add(A.Block.size(r, n), b), end)) ->
  {Gv9.State.exps(own9, t, [Rt.L(0n), Rt.N(0n), Rt.L(4n), Me0.Copy.at(Rt.N(0n)), Rt.L(3n)], Me0.Copy.ls(w, i, v, tw, n, r, [Nt.Wd.num{b}])) == Some{[w, Nt.Wd.num{0n}, Nt.Wd.num{n}, Nt.Wd.adr{3n+b}, tw]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match t:
    case Nt.State{_, _, _, _, _}:
      +x1 = Me0.Place.exp(b, r, 0n)
      +l2 = {[tw] : List<&2, Nt.Wd>}
      +l1 = {[Nt.Wd.adr{3n+b}, tw] : List<&2, Nt.Wd>}
      +m1 = {Nt.Wds.cons(x1, Some{l2}) : Maybe<&2, List<&2, Nt.Wd>>}
      Ao.cons(Some{w}, w, Nt.Wds.cons(Some{Nt.Wd.num{0n}}, Nt.Wds.cons(Some{Nt.Wd.num{n}}, m1)), Con{Nt.Wd.num{0n}, Con{Nt.Wd.num{n}, l1}}, {==},
        Ao.cons(Some{Nt.Wd.num{0n}}, Nt.Wd.num{0n}, Nt.Wds.cons(Some{Nt.Wd.num{n}}, m1), Con{Nt.Wd.num{n}, l1}, {==}, Ao.cons(Some{Nt.Wd.num{n}}, Nt.Wd.num{n}, m1, l1, {==},
          Ao.cons(x1, Nt.Wd.adr{3n+b}, Some{l2}, l2, Me0.at.exp(b, r, 0n, end, c, L.le.skip(3n, Nat.mul(n, r), b, end, hi)), {==}))))

def put.args(+own9: Ow.Own, u: Nt.State, +w: Nt.Wd, +i: Nat, +n: Nat, +r: Nat, +b: Nat, +v: Nt.Wd, +tw: Nt.Wd, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +in: Sp.Le(Nat.add(r, Ag.Place(r, i, b)), end)) ->
  {Gv9.State.exps(own9, u, [Rt.L(2n), Me0.Copy.at(Rt.L(1n)), Rt.N(0n), Rt.L(5n)], Me0.Copy.ls(w, i, v, tw, n, r, [Nt.Wd.num{b}, Nt.Wd.num{0n}])) == Some{[v, Nt.Wd.adr{Ag.Place(r, i, b)}, Nt.Wd.num{0n}, Nt.Wd.num{r}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      +x = Ag.Place(r, i, b)
      +e = Me0.Place.exp(b, r, i)
      +l = {[Nt.Wd.num{0n}, Nt.Wd.num{r}] : List<&2, Nt.Wd>}
      Ao.cons(Some{v}, v, Nt.Wds.cons(e, Some{l}), Con{Nt.Wd.adr{x}, l}, {==}, Ao.cons(e, Nt.Wd.adr{x}, Some{l}, l, Me0.at.exp(b, r, i, end, c, K.le.trans(x, Nat.add(r, x), end, L.le.up(r, x), in)), {==}))

def seal.args(+own9: Ow.Own, u: Nt.State, +w: Nt.Wd, +i: Nat, +n: Nat, +r: Nat, +b: Nat, +v: Nt.Wd, +tw: Nt.Wd, +more: List<&2, Nt.Wd>, +fb: {Nt.Nat.fits(b) == True{} : Bool}) ->
  {Gv9.State.exps(own9, u, [Me0.Copy.b(), Rt.L(4n), Rt.L(3n)], Me0.Copy.ls(w, i, v, tw, n, r, Con{Nt.Wd.num{b}, more})) == Some{[Nt.Wd.adr{b}, Nt.Wd.num{n}, tw]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.cons(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{b}), Nt.Wd.adr{b}, Some{[Nt.Wd.num{n}, tw]}, [Nt.Wd.num{n}, tw], Me0.b.exp(b, fb), {==})

def Copy.val(+own9: Ow.Own, +s: Nt.State, +v: Nt.Wd, w: Maybe<&2, A.Row()>) -> Data:
  match w:
    case None{}:
      {v == Nt.Wd.none{} : Nt.Wd}
    case Some{+w}:
      Sp.And({Nt.Exp.test.run(Nt.Test.none{}, Some{v}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, Aw0.Val(own9, s, v, w))

def copy.val.moves(+own9: Ow.Own, +s: Nt.State, +t: Nt.State, +v: Nt.Wd, w: Maybe<&2, A.Row()>, +mv: As.Moves(s, t), h: Copy.val(own9, s, v, w)) -> Copy.val(own9, t, v, w):
  match w h:
    case None{} e:
      e
    case Some{+w} Tuple{e, val}:
      (e, Aw0.val.moves(own9, s, t, v, w, mv, val))

def copy.seal(+own9: Ow.Own, +q: Nat, +t: A.Sh, +b0: Nat, +k: Nat, +i: Nat, +s0: Nat, +ea: List<&2, A.Row()>, +w: A.Row(), +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +u: Nt.State, +fs: List<&2, Nt.Fun>, +found: Me0.Copy.found(fs), +o: Nt.Res, +rp: Nt.Res, +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +sc: A.Row.is(A.Sh.r(t), w), +fresh: Ase.Fresh(t, k, At.Els.cut(Nt.Flat.size(k), s0, ea)),
  +b: Nat, +room: Me0.Copy.room(t, k, ds, max, b, s), +mv: As.Moves(s, u), +lp: Me0.Loop(A.Sh.r(t), ds, max, Ase.Size(t, Nt.Flat.size(k)), b, Nt.State.flat(s), Nt.State.flat(u), At.Els.cut(Nt.Flat.size(k), s0, ea)),
  +did: Aw.Did(u, Nt.State.flat(u), Au.Row.puts(w, Ag.Place(A.Sh.r(t), i, b)), rp),
  g: @+u2: Nt.State -> @+x: Nt.Res -> {rp == Nt.Res.ret{Nt.Wd.num{0n}, u2} : Nt.Res} -> {Ase0.Seal.run(own9, 2n+q, b, Nt.Flat.size(k), t, b0, False{}, u2, fs) == x : Nt.Res} -> {o == x : Nt.Res}) -> Ad2.Born(ds, max, s, o, k, Me0.Copy.tree(t, k, i, s0, ea, Some{w})):
  (+len, _) = sc
  (_, (+c, (_, +hi))) = room
  (+u2, (+e2, (+m2, +has))) = did
  +r = A.Sh.r(t)
  +n = Nt.Flat.size(k)
  +es = At.Els.cut(n, s0, ea)
  +f = Nt.State.flat(s)
  +g1 = Nt.State.flat(u)
  +f2 = Nt.State.flat(u2)
  +l2 = {Me0.loop.put(r, ds, max, Ase.Size(t, n), b, f, g1, f2, es, i, w, len, Me0.fresh.fine(t, k, es, fresh), Me0.in.place(r, i, n, b, Nat.add(Ase.Size(t, n), b), lt, K.le.refl(Nat.add(Ase.Size(t, n), b))), has, lp) : Me0.Loop(r, ds, max, Ase.Size(t, n), b, f, f2, A.Els.set(es, i, w))}
  Me0.gives.up(ds, max, s, u2, Ase0.Seal.run(own9, 2n+q, b, n, t, b0, False{}, u2, fs), o, k, Me0.Copy.tree(t, k, i, s0, ea, Some{w}), As.moves.trans(s, u, u2, mv, m2),
    loop.seal(own9, q, t, b0, False{}, k, A.Els.set(es, i, w), Me0.Copy.tree(t, k, i, s0, ea, Some{w}), ds, max, b, u2, f, f2, fs, Me0.copy.sealed(fs, found), {==}, c, Me0.copy.fresh(t, k, i, es, w, sc, fresh), hi, Me0.copy.tree(t, k, i, s0, ea, w, lt), l2),
    +y => j => g(u2, y, e2, j))

def copy.tail(+own9: Ow.Own, +q: Nat, +t: A.Sh, +b0: Nat, +k: Nat, +i: Nat, +s0: Nat, +ea: List<&2, A.Row()>, +wa: Nt.Wd, +v: Nt.Wd, w: Maybe<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +u: Nt.State, +fs: List<&2, Nt.Fun>, +found: Me0.Copy.found(fs), +o: Nt.Res, +good: Me0.Copy.new(A.Sh.r(t), Nt.Flat.size(k), i, w), +val: Copy.val(own9, u, v, w),
  +fresh: Ase.Fresh(t, k, At.Els.cut(Nt.Flat.size(k), s0, ea)), +b: Nat, +room: Me0.Copy.room(t, k, ds, max, b, s), +few: Sp.Le(1n+A.Sh.r(t), 2n+q), +fb: {Nt.Nat.fits(b) == True{} : Bool}, +mv: As.Moves(s, u),
  +lp: Me0.Loop(A.Sh.r(t), ds, max, Ase.Size(t, Nt.Flat.size(k)), b, Nt.State.flat(s), Nt.State.flat(u), At.Els.cut(Nt.Flat.size(k), s0, ea)),
  g: @+x: Nt.Res -> D0.Does(own9, Me0.Copy.tail(), 2n+q, Me0.Copy.ls(wa, i, v, A.Sh.wd(t, b0), Nt.Flat.size(k), A.Sh.r(t), [Nt.Wd.num{b}, Nt.Wd.num{0n}]), u, fs, x) -> {o == x : Nt.Res}) -> Ad2.Born(ds, max, s, o, k, Me0.Copy.tree(t, k, i, s0, ea, w)):
  match w good val:
    case None{} _ +e:
      (_, (+c, (_, +hi))) = room
      +n = Nt.Flat.size(k)
      +tw = A.Sh.wd(t, b0)
      +z = A.Els.tree(t, k, s0, ea)
      +ls = {Me0.Copy.ls(wa, i, v, tw, n, A.Sh.r(t), [Nt.Wd.num{b}, Nt.Wd.num{0n}]) : List<&2, Nt.Wd>}
      Me0.gives.up(ds, max, s, u, Ase0.Seal.run(own9, 2n+q, b, n, t, b0, False{}, u, fs), o, k, z, mv,
        loop.seal(own9, q, t, b0, False{}, k, At.Els.cut(n, s0, ea), z, ds, max, b, u, Nt.State.flat(s), Nt.State.flat(u), fs, Me0.copy.sealed(fs, found), {==}, c, fresh, hi, Me0.cut.tree(t, k, s0, ea), lp),
        +y => j => g(y, tail.none(own9, 2n+q, wa, i, n, A.Sh.r(t), b, v, tw, u, fs, y, Ar0.none.test(own9, u, 2n, v, True{}, ls, {==}, (%Equal.sym(Nt.Wd, v, Nt.Wd.none{}, e) : {Nt.Exp.test.run(Nt.Test.none{}, Some{_}, Some{Nt.Wd.none{}}) == Some{True{}} : Maybe<&2, Bool>}; {==})),
          seal.args(own9, u, wa, i, n, A.Sh.r(t), b, v, tw, [Nt.Wd.num{0n}], fb), j)))
    case Some{+w} Tuple{+lt, Tuple{+len, +cs}} Tuple{+some, +val}:
      (_, (+c, (_, +hi))) = room
      +sc = {(len, cs) : A.Row.is(A.Sh.r(t), w)}
      +r = A.Sh.r(t)
      +n = Nt.Flat.size(k)
      +tw = A.Sh.wd(t, b0)
      +x = Ag.Place(r, i, b)
      +g1 = Nt.State.flat(u)
      +ee = {Equal.sym(Nat, A.Flat.end(g1), A.Flat.end(Nt.State.flat(s)), Me0.loop.end(r, ds, max, Ase.Size(t, n), b, Nt.State.flat(s), g1, At.Els.cut(n, s0, ea), lp)) : {A.Flat.end(Nt.State.flat(s)) == A.Flat.end(g1) : Nat}}
      +in = {Me0.in.place(r, i, n, b, A.Flat.end(Nt.State.flat(s)), lt, hi) : Sp.Le(Nat.add(r, x), A.Flat.end(Nt.State.flat(s)))}
      +c1 = {(%ee : Ft.Cap(Sp.Pages.most(), _); c) : Ft.Cap(Sp.Pages.most(), A.Flat.end(g1))}
      +in1 = {(%ee : Sp.Le(Nat.add(r, x), _); in) : Sp.Le(Nat.add(r, x), A.Flat.end(g1))}
      copy.seal(own9, q, t, b0, k, i, s0, ea, w, ds, max, s, u, fs, found, o, Aw0.Set.run(own9, 2n+q, v, x, 0n, r, u, fs), lt, sc, fresh, b, room, mv, lp,
        Aw0.set.run(own9, 2n+q, v, w, x, r, u, g1, fs, Me0.copy.set(fs, found), {==}, c1, len, in1, few, val),
        +u2 => +y => +ep => j => g(y, tail.put(own9, 2n+q, wa, i, n, r, b, x, v, tw, u, u2, fs, y, Ar0.none.test(own9, u, 2n, v, False{}, Me0.Copy.ls(wa, i, v, tw, n, r, [Nt.Wd.num{b}, Nt.Wd.num{0n}]), {==}, some),
          put.args(own9, u, wa, i, n, r, b, v, tw, A.Flat.end(g1), c1, in1), ep, seal.args(own9, u2, wa, i, n, r, b, v, tw, [Nt.Wd.num{0n}, Nt.Wd.num{0n}], fb), j)))

def copy.last(+own9: Ow.Own, +q: Nat, +t: A.Sh, +b0: Nat, +k: Nat, +i: Nat, +s0: Nat, +ea: List<&2, A.Row()>, +wa: Nt.Wd, +v: Nt.Wd, +w: Maybe<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Me0.Copy.found(fs), +o: Nt.Res, +ra: Nt.Res, +good: Me0.Copy.good(t, k, i, s0, ea, w),
  +b: Nat, +room: Me0.Copy.room(t, k, ds, max, b, s), +val: Copy.val(own9, s, v, w), +few: Sp.Le(1n+A.Sh.r(t), 2n+q), +fb: {Nt.Nat.fits(b) == True{} : Bool}, h: Af.Ended(A.Sh.r(t), s, Nt.State.flat(s), At.Els.cut(Nt.Flat.size(k), s0, ea), 3n+b, ra),
  g: @+u: Nt.State -> @+x: Nt.Res -> {ra == Nt.Res.ret{Nt.Wd.num{0n}, u} : Nt.Res} -> D0.Does(own9, Me0.Copy.tail(), 2n+q, Me0.Copy.ls(wa, i, v, A.Sh.wd(t, b0), Nt.Flat.size(k), A.Sh.r(t), [Nt.Wd.num{b}, Nt.Wd.num{0n}]), u, fs, x) -> {o == x : Nt.Res}) ->
  Ad2.Born(ds, max, s, o, k, Me0.Copy.tree(t, k, i, s0, ea, w)):
  (_, (new, _)) = good
  (+flat, (+c, (+place, +hi))) = room
  (+u, (+e, fd)) = h
  +r = A.Sh.r(t)
  +n = Nt.Flat.size(k)
  +f = Nt.State.flat(s)
  +g1 = Nt.State.flat(u)
  +es = At.Els.cut(n, s0, ea)
  +ml = {Me0.loop.of(r, ds, max, Ase.Size(t, n), b, s, u, f, es, Me0.loop.fit(r, A.Els.len(es), n, b, At.cut.len(n, s0, ea)), place, flat, fd) : Sp.And(As.Moves(s, u), Me0.Loop(r, ds, max, Ase.Size(t, n), b, f, g1, es))}
  +mv = {L.fst(As.Moves(s, u), Me0.Loop(r, ds, max, Ase.Size(t, n), b, f, g1, es), ml) : As.Moves(s, u)}
  copy.tail(own9, q, t, b0, k, i, s0, ea, wa, v, w, ds, max, s, u, fs, found, o, new, copy.val.moves(own9, s, u, v, w, mv, val), Me0.cut.fresh(t, k, i, s0, ea, w, good), b, room, few, fb, mv,
    L.snd(As.Moves(s, u), Me0.Loop(r, ds, max, Ase.Size(t, n), b, f, g1, es), ml), +x => j => g(u, x, e, j))

def copy.some(+own9: Ow.Own, +q: Nat, +a: Nat, +s0: Nat, +k: Nat, +ou: Bool, +i: Nat, +v: Nt.Wd, +w: Maybe<&2, A.Row()>, +t: A.Sh, +b0: Nat, +x: A.Blk, +ds: List<&2, A.Blk>, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +u: Nt.State, +fs: List<&2, Nt.Fun>, +found: Me0.Copy.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +good: Me0.Copy.good(t, k, i, s0, ea, w), +flat: A.Flat.is(Nt.State.flat(u), ds, max), +b: Nat, +place: Af.Place(ds, Nt.Flat.ws(Nt.State.flat(u)), Ase.Size(t, Nt.Flat.size(k)), b), +from: Af.Source(ds, t, b0, x, a, ea), +hi: Sp.Le(Nat.add(Ase.Size(t, Nt.Flat.size(k)), b), A.Flat.end(Nt.State.flat(u))), +steps: Sp.Le(Me0.Steps(max), 3n+q),
  +room: {Arg0.Room.run(own9, 2n+q, Ase.Size(t, Nt.Flat.size(k)), s, fs) == Nt.Res.ret{Nt.Wd.num{b}, u} : Nt.Res}, +mv: As.Moves(s, u), +val: Copy.val(own9, s, v, w)) -> Ad2.Born(ds, max, s, Copy.run(own9, 3n+q, Nt.Wd.arr{a, s0, k, ou}, i, v, A.Sh.wd(t, b0), s, fs), k, Me0.Copy.tree(t, k, i, s0, ea, w)):
  +n = Nt.Flat.size(k)
  +r = A.Sh.r(t)
  +f = Nt.State.flat(u)
  +end = A.Flat.end(f)
  +wa = {Nt.Wd.arr{a, s0, k, ou} : Nt.Wd}
  +top = Nat.add(Ase.Size(t, n), b)
  +tw = A.Sh.wd(t, b0)
  +xx = Nat.mul(n, r)
  +c = As.flat.cap(f, ds, max, hm, flat)
  +hz = {hi : Sp.Le(Nat.add(3n+xx, b), end)}
  +mo = {Ad2.end.most(f, ds, max, flat) : Sp.Le(end, Ad2.Most(max))}
  +deep = {Me0.good.deep(t, k, i, s0, ea, w, good) : Sp.Le(k, Nt.Flat.depth())}
  +nn = {K.add.zero(n) : {Nat.add(n, 0n) == n : Nat}}
  +nx = {Ac.mul.up(n, r, L.fst(Sp.Le(1n, r), Sp.Le(r, 8n), Ad2.sh.most(t, Me0.good.sh(t, k, i, s0, ea, w, good)))) : Sp.Le(n, xx)}
  +sz = {Ft.below(Ase.Size(t, n), end, c, K.le.trans(Ase.Size(t, n), Nat.add(Ase.Size(t, n), b), end, K.le.add(Ase.Size(t, n), b), hi)) : {Nt.Nat.fits(A.Block.size(r, n)) == True{} : Bool}}
  +fr = {Ft.fits.le(r, 8, L.snd(Sp.Le(1n, r), Sp.Le(r, 8n), Ad2.sh.most(t, Me0.good.sh(t, k, i, s0, ea, w, good)))) : {Nt.Nat.fits(r) == True{} : Bool}}
  +fb = {Ft.below(b, end, c, L.le.skip(0n, 3n+xx, b, end, hz)) : {Nt.Nat.fits(b) == True{} : Bool}}
  +run = Copy.run(own9, 3n+q, wa, i, v, tw, s, fs)
  +ls = Me0.Copy.ls(wa, i, v, tw, n, r, [Nt.Wd.num{b}])
  Me0.gives.up(ds, max, s, u, run, run, k, Me0.Copy.tree(t, k, i, s0, ea, w), mv,
    copy.last(own9, q, t, b0, k, i, s0, ea, wa, v, w, ds, max, u, fs, found, run, Af0.All.run(own9, 2n+q, wa, 0n, n, 3n+b, t, b0, u, fs), good, b, (flat, (c, (place, hi))), copy.val.moves(own9, s, u, v, w, mv, val),
      K.le.trans(1n+r, 9n, 2n+q, L.snd(Sp.Le(1n, r), Sp.Le(r, 8n), Ad2.sh.most(t, Me0.good.sh(t, k, i, s0, ea, w, good))), L.lin([q, Ad2.Most(max), end, xx, b], L.C{9n}, L.P{L.C{2n}, L.V{0n}}, [L.F{L.P{L.V{1n}, L.P{L.V{1n}, L.C{8n}}}, L.P{L.C{3n}, L.V{0n}}}, L.F{L.V{2n}, L.V{1n}}, L.F{L.P{L.P{L.C{3n}, L.V{3n}}, L.V{4n}}, L.V{2n}}], (steps, (mo, (hz, Unit{}))), {==})),
      fb,
      Af0.all.run(own9, 2n+q, n, top, a, s0, k, ou, 0n, n, 3n+b, t, b0, x, ds, ea, max, u, f, fs, Me0.copy.all(fs, found), {==}, c, flat, from, Af.place.free(ds, Nt.Flat.ws(f), Ase.Size(t, n), b, 3n+b, top, L.le.up(1n, 2n+b), K.le.refl(top), place), nn, Me0.loop.fit(r, n, n, b, {==}), hi,
        Me0.good.le(t, k, i, s0, ea, w, good), L.lin([n, end, q, Ad2.Most(max), b, xx], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.C{2n}, L.V{2n}}, [L.F{L.P{L.V{3n}, L.P{L.V{3n}, L.C{8n}}}, L.P{L.C{3n}, L.V{2n}}}, L.F{L.V{1n}, L.V{3n}}, L.F{L.V{1n}, L.V{3n}}, L.F{L.P{L.P{L.C{3n}, L.V{5n}}, L.V{4n}}, L.V{1n}}, L.F{L.V{0n}, L.V{5n}}], (steps, (mo, (mo, (hz, (nx, Unit{}))))), {==})),
      +u1 => +y => ra => h => copy.head(own9, 2n+q, wa, i, v, tw, s, fs, y, found, copy.does(own9, 2n+q, wa, i, n, r, A.Block.size(r, n), v, tw, s, Nt.Wd.num{b}, u, fs, y, count.at(own9, a, s0, k, ou, [Nt.Wd.num{i}, v, tw], s, deep), width.at(own9, 3n, t, b0, False{}, [wa, Nt.Wd.num{i}, v, tw, Nt.Wd.num{n}], s, fr, {==}),
        size.at(own9, wa, i, v, tw, n, r, s, sz), room, copy.yes(own9, 2n+q, ls, b, u, fs, y, {==}, rest.does(own9, 2n+q, wa, i, n, r, b, 3n+b, v, tw, u, u1, fs, y, all.args(own9, u, wa, i, n, r, b, v, tw, end, c, hi), ra, h))))),
    +x => h => h)

def copy.end(+own9: Ow.Own, +q: Nat, +a: Nat, +s0: Nat, +k: Nat, +ou: Bool, +i: Nat, +v: Nt.Wd, +w: Maybe<&2, A.Row()>, +t: A.Sh, +b0: Nat, +y: A.Blk, +ds: List<&2, A.Blk>, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Me0.Copy.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +good: Me0.Copy.good(t, k, i, s0, ea, w), +from: Af.Source(ds, t, b0, y, a, ea), +steps: Sp.Le(Me0.Steps(max), 3n+q), +val: Copy.val(own9, s, v, w), +fits: {Nt.Nat.fits(Ase.Size(t, Nt.Flat.size(k))) == True{} : Bool}, +fr: {Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool}, h: Arg.Roomed(ds, max, Ase.Size(t, Nt.Flat.size(k)), s, Arg0.Room.run(own9, 2n+q, Ase.Size(t, Nt.Flat.size(k)), s, fs))) ->
  Ad2.Bears(ds, max, s, Copy.run(own9, 3n+q, Nt.Wd.arr{a, s0, k, ou}, i, v, A.Sh.wd(t, b0), s, fs), k, Me0.Copy.tree(t, k, i, s0, ea, w)):
  match h:
    case Tuple{+x, Tuple{+u, Tuple{ra, Tuple{mv, Tuple{is0, Inl{e}}}}}}:
      +n = Nt.Flat.size(k)
      +r = A.Sh.r(t)
      +wa = {Nt.Wd.arr{a, s0, k, ou} : Nt.Wd}
      +tw = A.Sh.wd(t, b0)
      +z = Ase.Size(t, n)
      +r1 = {(%e : {Arg0.Room.run(own9, 2n+q, z, s, fs) == Nt.Res.ret{_, u} : Nt.Res}; ra) : {Arg0.Room.run(own9, 2n+q, z, s, fs) == Nt.Res.ret{Nt.Wd.none{}, u} : Nt.Res}}
      Inl{(u, (copy.head(own9, 2n+q, wa, i, v, tw, s, fs, Nt.Res.ret{Nt.Wd.none{}, u}, found, copy.does(own9, 2n+q, wa, i, n, r, A.Block.size(r, n), v, tw, s, Nt.Wd.none{}, u, fs, Nt.Res.ret{Nt.Wd.none{}, u}, count.at(own9, a, s0, k, ou, [Nt.Wd.num{i}, v, tw], s, Me0.good.deep(t, k, i, s0, ea, w, good)),
        width.at(own9, 3n, t, b0, False{}, [wa, Nt.Wd.num{i}, v, tw, Nt.Wd.num{n}], s, fr, {==}), size.at(own9, wa, i, v, tw, n, r, s, fits), r1, copy.no(own9, 2n+q, Me0.Copy.ls(wa, i, v, tw, n, r, [Nt.Wd.none{}]), u, fs, {==}))), (mv, is0)))}
    case Tuple{+x, Tuple{+u, Tuple{ra, Tuple{+mv, Tuple{is0, Inr{Tuple{+b, Tuple{e, Tuple{place, le}}}}}}}}}:
      +z = Ase.Size(t, Nt.Flat.size(k))
      +r1 = {(%e : {Arg0.Room.run(own9, 2n+q, z, s, fs) == Nt.Res.ret{_, u} : Nt.Res}; ra) : {Arg0.Room.run(own9, 2n+q, z, s, fs) == Nt.Res.ret{Nt.Wd.num{b}, u} : Nt.Res}}
      Inr{copy.some(own9, q, a, s0, k, ou, i, v, w, t, b0, y, ds, ea, max, s, u, fs, found, hm, good, is0, b, place, from, le, steps, r1, mv, val)}

def copy.born(+own9: Ow.Own, q: Nat, +a: Nat, +s0: Nat, +k: Nat, +ou: Bool, +i: Nat, +v: Nt.Wd, +w: Maybe<&2, A.Row()>, +t: A.Sh, +b0: Nat, +y: A.Blk, +ds: List<&2, A.Blk>, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Copy.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +good: Me0.Copy.good(t, k, i, s0, ea, w), +from: Af.Source(ds, t, b0, y, a, ea), +steps: Sp.Le(Me0.Steps(max), q), +val: Copy.val(own9, s, v, w)) ->
  Ad2.Bears(ds, max, s, Copy.run(own9, q, Nt.Wd.arr{a, s0, k, ou}, i, v, A.Sh.wd(t, b0), s, fs), k, Me0.Copy.tree(t, k, i, s0, ea, w)):
  match q:
    case 0n:
      K.ff(Ad2.Bears(ds, max, s, Copy.run(own9, 0n, Nt.Wd.arr{a, s0, k, ou}, i, v, A.Sh.wd(t, b0), s, fs), k, Me0.Copy.tree(t, k, i, s0, ea, w)), L.lin([Ad2.Most(max)], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{0n}, L.P{L.V{0n}, L.C{8n}}}, L.C{0n}}], (steps, Unit{}), {==}))
    case 1n:
      K.ff(Ad2.Bears(ds, max, s, Copy.run(own9, 1n, Nt.Wd.arr{a, s0, k, ou}, i, v, A.Sh.wd(t, b0), s, fs), k, Me0.Copy.tree(t, k, i, s0, ea, w)), L.lin([Ad2.Most(max)], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{0n}, L.P{L.V{0n}, L.C{8n}}}, L.C{1n}}], (steps, Unit{}), {==}))
    case 2n:
      K.ff(Ad2.Bears(ds, max, s, Copy.run(own9, 2n, Nt.Wd.arr{a, s0, k, ou}, i, v, A.Sh.wd(t, b0), s, fs), k, Me0.Copy.tree(t, k, i, s0, ea, w)), L.lin([Ad2.Most(max)], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{0n}, L.P{L.V{0n}, L.C{8n}}}, L.C{2n}}], (steps, Unit{}), {==}))
    case 3n+(+p):
      +z = A.Block.size(A.Sh.r(t), Nt.Flat.size(k))
      +sh = Me0.good.sh(t, k, i, s0, ea, w, good)
      +ask = Ad2.ask(t, k, sh, Me0.good.deep(t, k, i, s0, ea, w, good))
      copy.end(own9, p, a, s0, k, ou, i, v, w, t, b0, y, ds, ea, max, s, fs, found, hm, good, from, steps, val, Ft.asked(z, A.Flat.end(f), As.flat.cap(f, ds, max, hm, flat), ask), Me0.sh.fits(t, sh),
        Arg0.room.run(own9, 2n+p, z, ds, max, fs, Me0.copy.room(fs, found), hm, ask, s, f, hf, hx, flat,
          Me0.room.steps(1n+p, ds, max, f, flat, steps)))

def copy.run(+own9: Ow.Own, +q: Nat, +a: Nat, +s0: Nat, +k: Nat, +ou: Bool, +i: Nat, +v: Nt.Wd, +w: Maybe<&2, A.Row()>, +t: A.Sh, +b0: Nat, +y: A.Blk, +ds: List<&2, A.Blk>, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Copy.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +good: Me0.Copy.good(t, k, i, s0, ea, w), +from: Af.Source(ds, t, b0, y, a, ea), +steps: Sp.Le(Me0.Steps(max), q), +val: Copy.val(own9, s, v, w)) ->
  Ad2.Tries(ds, max, s, Copy.run(own9, q, Nt.Wd.arr{a, s0, k, ou}, i, v, A.Sh.wd(t, b0), s, fs), k, Me0.Copy.tree(t, k, i, s0, ea, w)):
  Ad2.bears.tries(ds, max, s, Copy.run(own9, q, Nt.Wd.arr{a, s0, k, ou}, i, v, A.Sh.wd(t, b0), s, fs), k, Me0.Copy.tree(t, k, i, s0, ea, w), copy.born(own9, q, a, s0, k, ou, i, v, w, t, b0, y, ds, ea, max, s, f, fs, found, hm, hf, hx, flat, good, from, steps, val))
