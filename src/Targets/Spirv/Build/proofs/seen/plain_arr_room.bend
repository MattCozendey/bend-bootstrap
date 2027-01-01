# arr_room.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Runtime/proofs/arr_room.bend as Me0
import ./plain_gc_does.bend as D0
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/arr_state.bend as As
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../../Shared/proofs/nums.bend as Nu
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M

def High.run(+own9: Ow.Own, +k: Nat, +n: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.array.high()}, [Nt.Wd.num{n}], s, fs)

def more.goes(+own9: Ow.Own, t: Nt.State, +q: Nat, +g: Nat, +n: Nat, +x: Nt.Wd, +y: Nt.Wd, +z: Nt.Wd, +rest: List<&2, Nt.Wd>, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +r: Nt.Res,
  hf: {Nt.State.flat(t) == Me0.Grown(f, g) : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Me0.Grown(f, g))), +one: Sp.Le(1n, Nt.Flat.pages(f)), run: {High.run(own9, q, n, Ao.With(t, Me0.More(f, g)), fs) == r : Nt.Res}) ->
  D0.Does(own9, Rt.Room.more(g), q, Con{Nt.Wd.num{n}, Con{x, Con{y, Con{z, Con{Nt.Wd.num{A.Flat.end(f)}, rest}}}}}, t, fs, r):
  match t:
    case Nt.State{+m, +gs, +pages, +max0, +oks}:
      +e = A.Flat.end(Me0.Grown(f, g))
      (Nt.Wd.num{e}, (Nt.State{Nt.Wds.set(m, Nt.Flat.at(), Me0.More(f, g)), gs, pages, max0, oks}, (Ao.op.at(Nt.Op.add{}, Some{Nt.Wd.num{A.Flat.end(f)}}, Nt.Op.run(Nt.Op.mul{}, Nt.Wd.num{Nt.Page.words()}, Nt.Wd.num{g}), Nt.Wd.num{A.Flat.end(f)}, Nt.Wd.num{Nat.mul(g, Nt.Page.words())}, Some{Nt.Wd.num{e}}, {==},
          Ao.mul(Nt.Page.words(), g, Ft.below(Nat.mul(g, Nt.Page.words()), e, c, (%Me0.grown.end(f, g) : Sp.Le(Nat.mul(g, Nt.Page.words()), _); K.le.add(Nat.mul(g, Nt.Page.words()), A.Flat.end(f))))),
          Ao.add(A.Flat.end(f), Nat.mul(g, Nt.Page.words()), e, Me0.grown.end(f, g), Ft.below(e, e, c, K.le.refl(e)))),
        (Ao.store(Nt.State{m, gs, pages, max0, oks}, Me0.Grown(f, g), Some{Nt.Wd.adr{1n}}, 1n, Nt.Wd.num{e}, hf, {==}, Me0.two(g, f, one)),
          ([Nt.Wd.num{n}], ({==}, run))))))

def Room.does(+own9: Ow.Own, +c: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +t: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +s: Nt.State) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, u => Sp.And(D0.Does(own9, c, q, ls, t, fs, Nt.Res.ret{w, u}), Me0.Room.ends(ds, max, n, s, w, u))))

def Room.less(+own9: Ow.Own, +q: Nat, +n: Nat, +ds: List<&2, A.Blk>, +max: Nat, +fs: List<&2, Nt.Fun>) -> Type:
  @+t: Nt.State -> @+f: Nt.Wd -> {Nt.State.flat(t) == f : Nt.Wd} -> {Sp.State.max(t) == max : Nat} -> A.Flat.is(f, ds, max) -> Sp.Le(1n+max, Nat.add(q, Nt.Flat.pages(f))) -> Me0.High.got(ds, max, n, t, High.run(own9, q, n, t, fs))

def more.does(+own9: Ow.Own, +q: Nat, +g: Nat, +n: Nat, +x: Nt.Wd, +y: Nt.Wd, +z: Nt.Wd, +rest: List<&2, Nt.Wd>, +t: Nt.State, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +fs: List<&2, Nt.Fun>, +s: Nt.State,
  +hf: {Nt.State.flat(t) == Me0.Grown(f, g) : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Me0.Grown(f, g))), +one: Sp.Le(1n, Nt.Flat.pages(f)), +mv: As.Moves(s, t), h: Me0.High.got(ds, max, n, Ao.With(t, Me0.More(f, g)), High.run(own9, q, n, Ao.With(t, Me0.More(f, g)), fs))) ->
  Room.does(own9, Rt.Room.more(g), q, Con{Nt.Wd.num{n}, Con{x, Con{y, Con{z, Con{Nt.Wd.num{A.Flat.end(f)}, rest}}}}}, t, fs, ds, max, n, s):
  (+w, (+u, (run, (m2, (is2, a))))) = h
  (w, (u, (more.goes(own9, t, q, g, n, x, y, z, rest, f, fs, Nt.Res.ret{w, u}, hf, c, one, run), (As.moves.trans(s, Ao.With(t, Me0.More(f, g)), u, As.moves.trans(s, t, Ao.With(t, Me0.More(f, g)), mv, As.moves.with(t, Me0.More(f, g))), m2), (is2, a)))))

def more.all(+own9: Ow.Own, +q: Nat, +g: Nat, +n: Nat, +x: Nt.Wd, +y: Nt.Wd, +z: Nt.Wd, +rest: List<&2, Nt.Wd>, +t: Nt.State, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +fs: List<&2, Nt.Fun>, +s: Nt.State, +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hf: {Nt.State.flat(t) == Me0.Grown(f, g) : Nt.Wd}, +hm: {Sp.State.max(t) == max : Nat}, +one: Sp.Le(1n, Nt.Flat.pages(f)), +mv: As.Moves(s, t), +is0: A.Flat.is(f, ds, max), +le: Sp.Le(Nat.add(g, Nt.Flat.pages(f)), max), +some: Sp.Le(1n, g), +steps: Sp.Le(1n+max, 1n+Nat.add(q, Nt.Flat.pages(f))), ih: Room.less(own9, q, n, ds, max, fs)) ->
  Room.does(own9, Rt.Room.more(g), q, Con{Nt.Wd.num{n}, Con{x, Con{y, Con{z, Con{Nt.Wd.num{A.Flat.end(f)}, rest}}}}}, t, fs, ds, max, n, s):
  +p = Nt.Flat.pages(f)
  more.does(own9, q, g, n, x, y, z, rest, t, f, ds, max, fs, s, hf, Me0.page.cap(Me0.Grown(f, g), Nat.add(g, p), {==}, L.tr(Nat.add(g, p), max, U32.to_nat(Sp.Pages.most()), le, most)), one, mv,
    ih(Ao.With(t, Me0.More(f, g)), Me0.More(f, g), Ao.flat.with(t, Me0.More(f, g)), Me0.with.max(t, Me0.More(f, g), max, hm), Me0.more.is(f, g, ds, max, le, is0), L.lin([max, q, g, p], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.V{2n}, L.V{3n}}}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.P{L.V{1n}, L.V{3n}}}}, L.F{L.C{1n}, L.V{2n}}], (steps, (some, Unit{})), {==})))

def imm(+own9: Ow.Own, t: Nt.State, +w: Nt.Wd, +ls: List<&2, Nt.Wd>) -> {Gv9.State.exp(own9, t, Nt.Exp.imm{w}, ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match t:
    case Nt.State{_, _, _, _, _}:
      {==}

def none.test(+own9: Ow.Own, t: Nt.State, +i: Nat, +w: Nt.Wd, +b: Bool, +ls: List<&2, Nt.Wd>, +has: {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}, h: {Nt.Exp.test.run(Nt.Test.none{}, Some{w}, Some{Nt.Wd.none{}}) == Some{b} : Maybe<&2, Bool>}) ->
  {Gv9.State.test(own9, t, Nt.Test.none{}, Rt.L(i), Sl.Exp.any(), ls) == Some{b} : Maybe<&2, Bool>}:
  match t:
    case Nt.State{_, _, _, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, i), Some{w}, has) : {Nt.Exp.test.run(Nt.Test.none{}, _, Some{Nt.Wd.none{}}) == Some{b} : Maybe<&2, Bool>}
      h

def ret.does(+own9: Ow.Own, t: Nt.State, +q: Nat, +w: Nt.Wd, +ls: List<&2, Nt.Wd>, +fs: List<&2, Nt.Fun>) -> D0.Does(own9, Rt.Ret(w), q, ls, t, fs, Nt.Res.ret{w, t}):
  match t:
    case Nt.State{_, _, _, _, _}:
      (w, ({==}, {==}))

def then.no(+own9: Ow.Own, +g: Nat, +i: Nat, +no: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +t: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +s: Nt.State, has: {Nt.Wds.get(ls, i) == Some{Nt.Wd.none{}} : Maybe<&2, Nt.Wd>},
  h: Room.does(own9, no, q, ls, t, fs, ds, max, n, s)) -> Room.does(own9, Rt.Room.then(g, i, no), q, ls, t, fs, ds, max, n, s):
  (+w, (+u, (d, e))) = h
  (w, (u, (Inl{(none.test(own9, t, i, Nt.Wd.none{}, True{}, ls, has, {==}), d)}, e)))

def then.more(+own9: Ow.Own, +g: Nat, +i: Nat, +no: Nt.Ins, +p: Nat, +q: Nat, +ls: List<&2, Nt.Wd>, +t: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +s: Nt.State, has: {Nt.Wds.get(ls, i) == Some{Nt.Wd.num{p}} : Maybe<&2, Nt.Wd>},
  h: Room.does(own9, Rt.Room.more(g), q, ls, t, fs, ds, max, n, s)) -> Room.does(own9, Rt.Room.then(g, i, no), q, ls, t, fs, ds, max, n, s):
  (+w, (+u, (d, e))) = h
  (w, (u, (Inr{(none.test(own9, t, i, Nt.Wd.num{p}, False{}, ls, has, {==}), d)}, e)))

def grow.does(+own9: Ow.Own, +g: Nat, +c: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +t: Nt.State, +v: Nt.Wd, +u: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +s: Nt.State, made: {Nt.State.flat.grow(t, g) == Nt.Made{v, u} : Nt.Made},
  h: Room.does(own9, c, q, Nt.Wds.snoc(ls, v), u, fs, ds, max, n, s)) -> Room.does(own9, Nt.Ins.flat_grow{Rt.N(g), c}, q, ls, t, fs, ds, max, n, s):
  (+w, (+x, (d, e))) = h
  (w, (x, ((g, (v, (u, (imm(own9, t, Nt.Wd.num{g}, ls), (made, d))))), e)))

def grow.last(+own9: Ow.Own, +g: Nat, +some: Sp.Le(1n, g), +q: Nat, +n: Nat, +x: Nt.Wd, +y: Nt.Wd, +z: Nt.Wd, +t: Nt.State, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +fs: List<&2, Nt.Fun>, +s: Nt.State, +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hm: {Sp.State.max(t) == max : Nat}, +one: Sp.Le(1n, Nt.Flat.pages(f)), +mv: As.Moves(s, t), +is0: A.Flat.is(f, ds, max), +steps: Sp.Le(1n+max, 1n+Nat.add(q, Nt.Flat.pages(f))), ih: Room.less(own9, q, n, ds, max, fs), h: Me0.Grow.ends(t, f, g, max, Nt.State.flat.grow(t, g))) ->
  Room.does(own9, Nt.Ins.flat_grow{Rt.N(g), Rt.Room.then(g, 6n, Rt.Ret(Nt.Wd.none{}))}, q, Me0.Room.ls(n, x, y, z, f, [Nt.Wd.none{}]), t, fs, ds, max, n, s):
  match h:
    case Tuple{+v, Tuple{+u, Tuple{made, Tuple{+m2, Inl{Tuple{e, fu0}}}}}}:
      +fu = {fu0 : {Nt.State.flat(u) == f : Nt.Wd}}
      +m3 = {As.moves.trans(s, t, u, mv, m2) : As.Moves(s, u)}
      grow.does(own9, g, Rt.Room.then(g, 6n, Rt.Ret(Nt.Wd.none{})), q, Me0.Room.ls(n, x, y, z, f, [Nt.Wd.none{}]), t, v, u, fs, ds, max, n, s, made,
        then.no(own9, g, 6n, Rt.Ret(Nt.Wd.none{}), q, Me0.Room.ls(n, x, y, z, f, [Nt.Wd.none{}, v]), u, fs, ds, max, n, s, O.some(Nt.Wd, v, Nt.Wd.none{}, e),
          (Nt.Wd.none{}, (u, (ret.does(own9, u, q, Nt.Wd.none{}, Me0.Room.ls(n, x, y, z, f, [Nt.Wd.none{}, v]), fs), (m3, ((%Equal.sym(Nt.Wd, Nt.State.flat(u), f, fu) : A.Flat.is(_, ds, max); is0), Inl{{==}})))))))
    case Tuple{+v, Tuple{+u, Tuple{made, Tuple{+m2, Inr{Tuple{Tuple{+p, e}, Tuple{fu0, le0}}}}}}}:
      +fu = {fu0 : {Nt.State.flat(u) == Me0.Grown(f, g) : Nt.Wd}}
      +le = {le0 : Sp.Le(Nat.add(g, Nt.Flat.pages(f)), max)}
      grow.does(own9, g, Rt.Room.then(g, 6n, Rt.Ret(Nt.Wd.none{})), q, Me0.Room.ls(n, x, y, z, f, [Nt.Wd.none{}]), t, v, u, fs, ds, max, n, s, made,
        then.more(own9, g, 6n, Rt.Ret(Nt.Wd.none{}), p, q, Me0.Room.ls(n, x, y, z, f, [Nt.Wd.none{}, v]), u, fs, ds, max, n, s, O.some(Nt.Wd, v, Nt.Wd.num{p}, e),
          more.all(own9, q, g, n, x, y, z, [Nt.Wd.none{}, v], u, f, ds, max, fs, s, most, fu, Me0.moves.max(t, u, max, m2, hm), one, As.moves.trans(s, t, u, mv, m2), is0, le, some, steps, ih)))

def grow.first(+own9: Ow.Own, +b: Nat, +g: Nat, +big: Sp.Le(1n, b), +some: Sp.Le(1n, g), +q: Nat, +n: Nat, +x: Nt.Wd, +y: Nt.Wd, +z: Nt.Wd, +s: Nt.State, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +fs: List<&2, Nt.Fun>, +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hm: {Sp.State.max(s) == max : Nat}, +one: Sp.Le(1n, Nt.Flat.pages(f)), +is0: A.Flat.is(f, ds, max), +steps: Sp.Le(1n+max, 1n+Nat.add(q, Nt.Flat.pages(f))), ih: Room.less(own9, q, n, ds, max, fs), h: Me0.Grow.ends(s, f, b, max, Nt.State.flat.grow(s, b))) ->
  Room.does(own9, Nt.Ins.flat_grow{Rt.N(b), Rt.Room.then(b, 5n, Rt.Room.no(g))}, q, Me0.Room.ls(n, x, y, z, f, []), s, fs, ds, max, n, s):
  match h:
    case Tuple{+v, Tuple{+u, Tuple{made, Tuple{+m2, Inl{Tuple{e0, fu0}}}}}}:
      +e = {e0 : {v == Nt.Wd.none{} : Nt.Wd}}
      +fu = {fu0 : {Nt.State.flat(u) == f : Nt.Wd}}
      +hu = {Me0.moves.max(s, u, max, m2, hm) : {Sp.State.max(u) == max : Nat}}
      grow.does(own9, b, Rt.Room.then(b, 5n, Rt.Room.no(g)), q, Me0.Room.ls(n, x, y, z, f, []), s, v, u, fs, ds, max, n, s, made,
        then.no(own9, b, 5n, Rt.Room.no(g), q, Me0.Room.ls(n, x, y, z, f, [v]), u, fs, ds, max, n, s, O.some(Nt.Wd, v, Nt.Wd.none{}, e),
          (%Equal.sym(Nt.Wd, v, Nt.Wd.none{}, e) : Room.does(own9, Rt.Room.no(g), q, Me0.Room.ls(n, x, y, z, f, [_]), u, fs, ds, max, n, s);
            grow.last(own9, g, some, q, n, x, y, z, u, f, ds, max, fs, s, most, hu, one, m2, is0, steps, ih, Me0.grow.goes(u, f, g, max, fu, hu)))))
    case Tuple{+v, Tuple{+u, Tuple{made, Tuple{+m2, Inr{Tuple{Tuple{+p, e}, Tuple{fu0, le0}}}}}}}:
      +fu = {fu0 : {Nt.State.flat(u) == Me0.Grown(f, b) : Nt.Wd}}
      +le = {le0 : Sp.Le(Nat.add(b, Nt.Flat.pages(f)), max)}
      grow.does(own9, b, Rt.Room.then(b, 5n, Rt.Room.no(g)), q, Me0.Room.ls(n, x, y, z, f, []), s, v, u, fs, ds, max, n, s, made,
        then.more(own9, b, 5n, Rt.Room.no(g), p, q, Me0.Room.ls(n, x, y, z, f, [v]), u, fs, ds, max, n, s, O.some(Nt.Wd, v, Nt.Wd.num{p}, e),
          more.all(own9, q, b, n, x, y, z, [v], u, f, ds, max, fs, s, most, fu, Me0.moves.max(s, u, max, m2, hm), one, m2, is0, le, big, steps, ih)))

def tail.test(+own9: Ow.Own, t: Nt.State, +n: Nat, +x: Nt.Wd, +z: Nt.Wd, +from: Nat, +f: Nt.Wd, +b: Bool, fits: {Nt.Nat.fits(Nat.add(n, from)) == True{} : Bool}, h: {Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{A.Flat.end(f)}, Nt.Wd.num{Nat.add(n, from)}) == Some{b} : Maybe<&2, Bool>}) ->
  {Gv9.State.test(own9, t, Nt.Test.lt{}, Rt.L(4n), Rt.Add(Rt.L(2n), Rt.L(0n)), Me0.Room.ls(n, x, Nt.Wd.num{from}, z, f, [])) == Some{b} : Maybe<&2, Bool>}:
  match t:
    case Nt.State{_, _, _, _, _}:
      Ao.test.at(Nt.Test.lt{}, Some{Nt.Wd.num{A.Flat.end(f)}}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{from}, Nt.Wd.num{n}), Nt.Wd.num{A.Flat.end(f)}, Nt.Wd.num{Nat.add(n, from)}, Some{b}, {==}, Ao.add(from, n, Nat.add(n, from), {==}, fits), h)

def loc(+own9: Ow.Own, t: Nt.State, +i: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, h: {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Gv9.State.exp(own9, t, Rt.L(i), ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match t:
    case Nt.State{_, _, _, _, _}:
      h

def tail.yes(+own9: Ow.Own, +q: Nat, +n: Nat, +x: Nt.Wd, +z: Nt.Wd, +s: Nt.State, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +fs: List<&2, Nt.Fun>,
  test: {Gv9.State.test(own9, s, Nt.Test.lt{}, Rt.L(4n), Rt.Add(Rt.L(2n), Rt.L(0n)), Me0.Room.ls(n, x, Nt.Wd.num{A.Dir.end(ds)}, z, f, [])) == Some{True{}} : Maybe<&2, Bool>},
  h: Room.does(own9, Nt.Ins.flat_grow{Rt.N(Nu.n128()), Rt.Room.then(Nu.n128(), 5n, Rt.Room.no(Nu.n16()))}, q, Me0.Room.ls(n, x, Nt.Wd.num{A.Dir.end(ds)}, z, f, []), s, fs, ds, max, n, s)) -> Room.does(own9, Rt.Room.test(), q, Me0.Room.ls(n, x, Nt.Wd.num{A.Dir.end(ds)}, z, f, []), s, fs, ds, max, n, s):
  (+w, (+u, (d, e))) = h
  (w, (u, (Inl{(test, d)}, e)))

def tail.does(+own9: Ow.Own, +q: Nat, +n: Nat, +x: Nt.Wd, +z: Nt.Wd, +s: Nt.State, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +fs: List<&2, Nt.Fun>, +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hm: {Sp.State.max(s) == max : Nat},
  +one: Sp.Le(1n, Nt.Flat.pages(f)), +is0: A.Flat.is(f, ds, max), +fits: {Nt.Nat.fits(Nat.add(n, A.Dir.end(ds))) == True{} : Bool}, +steps: Sp.Le(1n+max, 1n+Nat.add(q, Nt.Flat.pages(f))), ih: Room.less(own9, q, n, ds, max, fs),
  o: Sp.Alt(Sp.Le(Nat.add(n, A.Dir.end(ds)), A.Flat.end(f)), Sp.Le(1n+A.Flat.end(f), Nat.add(n, A.Dir.end(ds))))) -> Room.does(own9, Rt.Room.test(), q, Me0.Room.ls(n, x, Nt.Wd.num{A.Dir.end(ds)}, z, f, []), s, fs, ds, max, n, s):
  match o:
    case Inl{+le}:
      +from = A.Dir.end(ds)
      (Nt.Wd.num{from}, (s, (Inr{(tail.test(own9, s, n, x, z, from, f, False{}, fits, O.less.no(A.Flat.end(f), Nat.add(n, from), le)), (Nt.Wd.num{from}, (loc(own9, s, 2n, Me0.Room.ls(n, x, Nt.Wd.num{from}, z, f, []), Nt.Wd.num{from}, {==}), {==})))},
        (As.moves.refl(s), ((%Equal.sym(Nt.Wd, Nt.State.flat(s), f, hf) : A.Flat.is(_, ds, max); is0), Inr{({==}, (%Equal.sym(Nt.Wd, Nt.State.flat(s), f, hf) : Sp.Le(Nat.add(n, from), A.Flat.end(_)); le))})))))
    case Inr{+lt}:
      tail.yes(own9, q, n, x, z, s, f, ds, max, fs, tail.test(own9, s, n, x, z, A.Dir.end(ds), f, True{}, fits, O.less.yes(A.Flat.end(f), Nat.add(n, A.Dir.end(ds)), lt)),
        grow.first(own9, Nu.n128(), Nu.n16(), {==}, {==}, q, n, x, Nt.Wd.num{A.Dir.end(ds)}, z, s, f, ds, max, fs, most, hm, one, is0, steps, ih, Me0.grow.goes(s, f, Nu.n128(), max, hf, hm)))

def if.exp(+own9: Ow.Own, t: Nt.State, +i: Nat, +x: Nat, +c: Nat, +e: Nat, +ls: List<&2, Nt.Wd>, +has: {Nt.Wds.get(ls, i) == Some{Nt.Wd.num{c}} : Maybe<&2, Nt.Wd>},
  h: {Nt.Exp.if.run(Some{Nat.is_eq(c, 0n)}, Some{Nt.Wd.num{x}}, Some{Nt.Wd.num{c}}) == Some{Nt.Wd.num{e}} : Maybe<&2, Nt.Wd>}) ->
  {Gv9.State.exp(own9, t, Rt.Room.or(i, x), ls) == Some{Nt.Wd.num{e}} : Maybe<&2, Nt.Wd>}:
  match t:
    case Nt.State{_, _, _, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, i), Some{Nt.Wd.num{c}}, has) : {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.eq{}, _, Some{Nt.Wd.num{0n}}), Some{Nt.Wd.num{x}}, _) == Some{Nt.Wd.num{e}} : Maybe<&2, Nt.Wd>}
      h

def get.imm(+own9: Ow.Own, +t: Nt.State, +f: Nt.Wd, +x: Nat, +w: Nt.Wd, +ls: List<&2, Nt.Wd>, hf: {Nt.State.flat(t) == f : Nt.Wd}, in: Ao.In(f, x), has: A.Is(Nt.Flat.ws(f), x, w)) -> {Nt.Flat.get(Nt.State.flat(t), Gv9.State.exp(own9, t, Rt.A(x), ls)) == Some{w} : Maybe<&2, Nt.Wd>}:
  Ao.fetch(t, f, Gv9.State.exp(own9, t, Rt.A(x), ls), x, w, hf, imm(own9, t, Nt.Wd.adr{x}, ls), in, has)

def head.body(+own9: Ow.Own, +test: Nt.Ins, +page: Nat, +q: Nat, +n: Nat, +s: Nt.State, +from: Nat, +fs: List<&2, Nt.Fun>, +c: Nat, +d: Nat, +e: Nat, +r: Nt.Res,
  gc: {Nt.Flat.get(Nt.State.flat(s), Gv9.State.exp(own9, s, Rt.A(0n), [Nt.Wd.num{n}])) == Some{Nt.Wd.num{c}} : Maybe<&2, Nt.Wd>},
  ec: {Gv9.State.exp(own9, s, Rt.Room.or(1n, Rt.Block.first()), [Nt.Wd.num{n}, Nt.Wd.num{c}]) == Some{Nt.Wd.num{from}} : Maybe<&2, Nt.Wd>},
  gd: {Nt.Flat.get(Nt.State.flat(s), Gv9.State.exp(own9, s, Rt.A(1n), [Nt.Wd.num{n}, Nt.Wd.num{c}, Nt.Wd.num{from}])) == Some{Nt.Wd.num{d}} : Maybe<&2, Nt.Wd>},
  ed: {Gv9.State.exp(own9, s, Rt.Room.or(3n, page), [Nt.Wd.num{n}, Nt.Wd.num{c}, Nt.Wd.num{from}, Nt.Wd.num{d}]) == Some{Nt.Wd.num{e}} : Maybe<&2, Nt.Wd>},
  h: D0.Does(own9, test, q, [Nt.Wd.num{n}, Nt.Wd.num{c}, Nt.Wd.num{from}, Nt.Wd.num{d}, Nt.Wd.num{e}], s, fs, r)) -> D0.Does(own9, Rt.Room.code(page, test), q, [Nt.Wd.num{n}], s, fs, r):
  (Nt.Wd.num{c}, (gc, (Nt.Wd.num{from}, (ec, (Nt.Wd.num{d}, (gd, (Nt.Wd.num{e}, (ed, h))))))))

def head.run(+own9: Ow.Own, +test: Nt.Ins, +page: Nat, +q: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.high()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.array.high()}, 1n, Rt.Room.code(page, test)}} : Maybe<&2, Nt.Fun>},
  len: {Nat.is_eq(1n, List.length(&2, Nt.Wd, ws)) == True{} : Bool}, h: D0.Does(own9, Rt.Room.code(page, test), q, ws, s, fs, r)) -> {Sp0.Fn.run(own9, 1n+q, Nt.Fn.rt{Rt.Rt.array.high()}, ws, s, fs) == r : Nt.Res}:
  D0.fun.run(own9, Nt.Fun{Nt.Fn.rt{Rt.Rt.array.high()}, 1n, Rt.Room.code(page, test)}, q, ws, s, fs, r, found, len, h, {==})

def head.at(+own9: Ow.Own, +q: Nat, +n: Nat, +s: Nt.State, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +fs: List<&2, Nt.Fun>, +found: Me0.High.found(fs), +c: Nat, +d: Nat,
  gc: {Nt.Flat.get(Nt.State.flat(s), Gv9.State.exp(own9, s, Rt.A(0n), [Nt.Wd.num{n}])) == Some{Nt.Wd.num{c}} : Maybe<&2, Nt.Wd>}, ec: {Nt.Exp.if.run(Some{Nat.is_eq(c, 0n)}, Some{Nt.Wd.num{Rt.Block.first()}}, Some{Nt.Wd.num{c}}) == Some{Nt.Wd.num{A.Dir.end(ds)}} : Maybe<&2, Nt.Wd>},
  gd: {Nt.Flat.get(Nt.State.flat(s), Gv9.State.exp(own9, s, Rt.A(1n), [Nt.Wd.num{n}, Nt.Wd.num{c}, Nt.Wd.num{A.Dir.end(ds)}])) == Some{Nt.Wd.num{d}} : Maybe<&2, Nt.Wd>}, ed: {Nt.Exp.if.run(Some{Nat.is_eq(d, 0n)}, Some{Nt.Wd.num{Nt.Page.words()}}, Some{Nt.Wd.num{d}}) == Some{Nt.Wd.num{A.Flat.end(f)}} : Maybe<&2, Nt.Wd>},
  h: Room.does(own9, Rt.Room.test(), q, Me0.Room.ls(n, Nt.Wd.num{c}, Nt.Wd.num{A.Dir.end(ds)}, Nt.Wd.num{d}, f, []), s, fs, ds, max, n, s)) -> Me0.High.got(ds, max, n, s, High.run(own9, 1n+q, n, s, fs)):
  (+w, (+u, (go, e))) = h
  +from = A.Dir.end(ds)
  (w, (u, (head.run(own9, Rt.Room.test(), Nt.Page.words(), q, [Nt.Wd.num{n}], s, fs, Nt.Res.ret{w, u}, found, {==},
      head.body(own9, Rt.Room.test(), Nt.Page.words(), q, n, s, from, fs, c, d, A.Flat.end(f), Nt.Res.ret{w, u}, gc, if.exp(own9, s, 1n, Rt.Block.first(), c, from, [Nt.Wd.num{n}, Nt.Wd.num{c}], {==}, ec), gd,
        if.exp(own9, s, 3n, Nt.Page.words(), d, A.Flat.end(f), [Nt.Wd.num{n}, Nt.Wd.num{c}, Nt.Wd.num{from}, Nt.Wd.num{d}], {==}, ed), go)), e)))

def head.does(+own9: Ow.Own, +q: Nat, +n: Nat, +s: Nt.State, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +fs: List<&2, Nt.Fun>, +found: Me0.High.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +two: Sp.Le(2n, A.Flat.end(f)),
  a: Me0.Reads(Nt.Flat.ws(f), 0n, Rt.Block.first(), A.Dir.end(ds)), b: Me0.Reads(Nt.Flat.ws(f), 1n, Nt.Page.words(), A.Flat.end(f)), h: @+x: Nt.Wd -> @+z: Nt.Wd -> Room.does(own9, Rt.Room.test(), q, Me0.Room.ls(n, x, Nt.Wd.num{A.Dir.end(ds)}, z, f, []), s, fs, ds, max, n, s)) ->
  Me0.High.got(ds, max, n, s, High.run(own9, 1n+q, n, s, fs)):
  match a b:
    case Tuple{+c, Tuple{ic, ec}} Tuple{+d, Tuple{id, ed}}:
      head.at(own9, q, n, s, f, ds, max, fs, found, c, d, get.imm(own9, s, f, 0n, Nt.Wd.num{c}, [Nt.Wd.num{n}], hf, K.le.trans(1n, 2n, A.Flat.end(f), {==}, two), ic), ec, get.imm(own9, s, f, 1n, Nt.Wd.num{d}, [Nt.Wd.num{n}, Nt.Wd.num{c}, Nt.Wd.num{A.Dir.end(ds)}], hf, two, id), ed,
        h(Nt.Wd.num{c}, Nt.Wd.num{d}))

def high.run(+own9: Ow.Own, k: Nat, +n: Nat, +ds: List<&2, A.Blk>, +max: Nat, +fs: List<&2, Nt.Fun>, +found: Me0.High.found(fs), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +ask: Sp.Le(n, U32.to_nat(Sp.Ask.most())), +s: Nt.State, +f: Nt.Wd,
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hm: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +steps: Sp.Le(1n+max, Nat.add(k, Nt.Flat.pages(f)))) -> Me0.High.got(ds, max, n, s, High.run(own9, k, n, s, fs)):
  match k:
    case 0n:
      K.ff(Me0.High.got(ds, max, n, s, High.run(own9, 0n, n, s, fs)), L.lin([max, Nt.Flat.pages(f)], L.C{1n}, L.C{0n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.V{1n}, L.V{0n}}], (steps, (Me0.flat.max(f, ds, max, flat), Unit{})), {==}))
    case 1n+(+q):
      +from = A.Dir.end(ds)
      +end = A.Flat.end(f)
      +one = Me0.flat.one(f, ds, max, flat)
      +two2 = Me0.page.two(Nt.Flat.pages(f), one)
      +c = As.flat.cap(f, ds, max, most, flat)
      +fits = Ft.near(Nat.add(n, from), end, c, Me0.asked(n, from, end, U32.to_nat(Sp.Ask.most()), ask, Me0.flat.end(f, ds, max, flat)))
      head.does(own9, q, n, s, f, ds, max, fs, found, hf, two2, Me0.flat.from(f, ds, max, flat), Me0.flat.to(f, ds, max, K.le.trans(1n, 2n, end, {==}, two2), flat),
        +x => +z => tail.does(own9, q, n, x, z, s, f, ds, max, fs, most, hf, hm, one, flat, fits, steps, +t => +g => a => b => c => d => high.run(own9, q, n, ds, max, fs, found, most, ask, t, g, a, b, c, d), M.le.or(Nat.add(n, from), end)))
