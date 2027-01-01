# arr_row.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/arr_row.bend as Me0
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ./plain_gc_does.bend as D0
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/arr_mem.bend as Am
import ../../../../../Compiler/Runtime/proofs/arr_push.bend as Au
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/arr_state.bend as As

def at.with(+own9: Gv9.Low, s: Nt.State, t: Nt.State, +a: Nat, +lo: Sp.Le(2n, a), h: As.Moves(s, t)) -> {Gv9.State.at(own9, t, a) == Gv9.State.at(own9, s, a) : Maybe<&2, Nt.Wd>}:
  match s t h:
    case Nt.State{+m, _, +pages, _, _} Nt.State{+n, _, +pages2, _, _} Tuple{o, Tuple{_, Tuple{e, _}}}:
      %Equal.sym(Nat, pages2, pages, e) : {Gv9.Mem.load(own9, n, _, Nt.Wd.adr{a}, 0n) == Gv9.Mem.load(own9, m, pages, Nt.Wd.adr{a}, 0n) : Maybe<&2, Nt.Wd>}
      Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, z => Bool.pick(Maybe<&2, Nt.Wd>, Ck.Ok(Gv9.rule(own9), a), z, None{}), Nt.Mem.load.if(Nt.Mem.has(a, pages), n, a), Nt.Mem.load.if(Nt.Mem.has(a, pages), m, a), Me0.only.at(m, n, pages, a, lo, o))

def Move.run(+own9: Gv9.Low, +k: Nat, +e: Nat, +x: Nat, +i: Nat, +r: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.array.move()}, [Nt.Wd.adr{e}, Nt.Wd.adr{x}, Nt.Wd.num{i}, Nt.Wd.num{r}], s, fs)

def move.end(+own9: Gv9.Low, s: Nt.State, +q: Nat, +e: Nat, +x: Nat, +r: Nat, +fs: List<&2, Nt.Fun>, +found: Me0.Move.found(fs)) -> {Move.run(own9, 1n+q, e, x, r, r, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      D0.fun.run(own9, Rt.Fun.array.move(), q, [Nt.Wd.adr{e}, Nt.Wd.adr{x}, Nt.Wd.num{r}, Nt.Wd.num{r}], Nt.State{m, gs, pages, max, oks}, fs, Nt.Res.ret{Nt.Wd.num{0n}, Nt.State{m, gs, pages, max, oks}}, found, {==},
        Inl{(O.some(Bool, Nat.is_eq(r, r), True{}, K.eq.refl(r)), (Nt.Wd.num{0n}, ({==}, {==})))}, {==})

def move.goes(+own9: Gv9.Low, s: Nt.State, +q: Nat, +e: Nat, +x: Nat, +i: Nat, +r: Nat, +v: Nt.Wd, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +u: Nt.Res, +found: Me0.Move.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +a: Ao.In(f, Nat.add(i, e)), +b: Ao.In(f, Nat.add(i, x)), +j: Sp.Le(1n+i, A.Flat.end(f)), +ne: {Nat.is_eq(i, r) == False{} : Bool}, +has: A.Is(Nt.Flat.ws(f), Nat.add(i, e), v), h: {Move.run(own9, q, e, x, 1n+i, r, Ao.With(s, Ao.Wrote(f, Nat.add(i, x), v)), fs) == u : Nt.Res}) ->
  {Move.run(own9, 1n+q, e, x, i, r, s, fs) == u : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s1 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +end = A.Flat.end(f)
      +ae = {Ao.plus(e, i, Nat.add(i, e), {==}, Ft.below(Nat.add(i, e), end, c, K.le.trans(Nat.add(i, e), 1n+Nat.add(i, e), end, L.le.up(1n, Nat.add(i, e)), a))) : {Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{e}, Nt.Wd.num{i}) == Some{Nt.Wd.adr{Nat.add(i, e)}} : Maybe<&2, Nt.Wd>}}
      +ax = {Ao.plus(x, i, Nat.add(i, x), {==}, Ft.below(Nat.add(i, x), end, c, K.le.trans(Nat.add(i, x), 1n+Nat.add(i, x), end, L.le.up(1n, Nat.add(i, x)), b))) : {Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{x}, Nt.Wd.num{i}) == Some{Nt.Wd.adr{Nat.add(i, x)}} : Maybe<&2, Nt.Wd>}}
      D0.fun.run(own9, Rt.Fun.array.move(), q, [Nt.Wd.adr{e}, Nt.Wd.adr{x}, Nt.Wd.num{i}, Nt.Wd.num{r}], s1, fs, u, found, {==},
        Inr{(O.some(Bool, Nat.is_eq(i, r), False{}, ne), (v, (Ao.fetch(s1, f, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{e}, Nt.Wd.num{i}), Nat.add(i, e), v, hf, ae, a, has),
          (v, (Ao.With(s1, Ao.Wrote(f, Nat.add(i, x), v)), ({==}, (Ao.store(s1, f, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{x}, Nt.Wd.num{i}), Nat.add(i, x), v, hf, ax, b),
            ([Nt.Wd.adr{e}, Nt.Wd.adr{x}, Nt.Wd.num{1n+i}, Nt.Wd.num{r}], (Ao.cons(Some{Nt.Wd.adr{e}}, Nt.Wd.adr{e}, Nt.Wds.cons(Some{Nt.Wd.adr{x}}, Nt.Wds.cons(Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{i}, Nt.Wd.num{1n}), Some{[Nt.Wd.num{r}]})), [Nt.Wd.adr{x}, Nt.Wd.num{1n+i}, Nt.Wd.num{r}], {==},
                Ao.cons(Some{Nt.Wd.adr{x}}, Nt.Wd.adr{x}, Nt.Wds.cons(Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{i}, Nt.Wd.num{1n}), Some{[Nt.Wd.num{r}]}), [Nt.Wd.num{1n+i}, Nt.Wd.num{r}], {==},
                  Ao.cons(Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{i}, Nt.Wd.num{1n}), Nt.Wd.num{1n+i}, Some{[Nt.Wd.num{r}]}, [Nt.Wd.num{r}], Ao.add(i, 1n, 1n+i, {==}, Ft.below(1n+i, end, c, j)), {==}))), h)))))))))}, {==})

def move.run(+own9: Gv9.Low, k: Nat, w: List<&2, Nt.Wd>, +e: Nat, +x: Nat, +i: Nat, +r: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Move.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +sum: {Nat.add(Nv.Wds.length(w), i) == r : Nat}, +far: Sp.Alt(Sp.Le(Nat.add(r, e), x), Sp.Le(Nat.add(r, x), e)), +top: Sp.Le(Nat.add(r, e), A.Flat.end(f)), +hi: Sp.Le(Nat.add(r, x), A.Flat.end(f)), +in: A.Row.in(w, Nt.Flat.ws(f), Nat.add(i, e)), +steps: Sp.Le(1n+Nv.Wds.length(w), k)) -> Me0.Did(s, f, Au.Row.puts(w, Nat.add(i, x)), Move.run(own9, k, e, x, i, r, s, fs)):
  match k w in:
    case 0n +w0 _:
      K.ff(Me0.Did(s, f, Au.Row.puts(w0, Nat.add(i, x)), Move.run(own9, 0n, e, x, i, r, s, fs)), steps)
    case 1n+(+q) Nil{} _:
      %sum : Me0.Did(s, f, Nil{}, Move.run(own9, 1n+q, e, x, i, _, s, fs))
      Me0.did.none(s, f, Move.run(own9, 1n+q, e, x, i, i, s, fs), hf, move.end(own9, s, q, e, x, i, fs, found))
    case 1n+(+q) Con{+v, +rest} Tuple{+has, +more}:
      +n = Nv.Wds.length(rest)
      +end = A.Flat.end(f)
      +y = Nat.add(i, x)
      +g = Ao.Wrote(f, y, v)
      +le = {L.le.eq(1n+Nat.add(n, i), r, sum) : Sp.Le(1n+Nat.add(n, i), r)}
      +ir = {L.le.skip(1n, n, i, r, le) : Sp.Le(1n+i, r)}
      +ps = {[Am.Put{y, v}] : List<&2, Am.Put>}
      Me0.did.step(s, f, y, v, Au.Row.puts(rest, 1n+y), Move.run(own9, q, e, x, 1n+i, r, Ao.With(s, g), fs), Move.run(own9, 1n+q, e, x, i, r, s, fs),
        move.run(own9, q, rest, e, x, 1n+i, r, Ao.With(s, g), g, fs, found, Ao.flat.with(s, g), (%Me0.wrote.end(f, y, v) : Ft.Cap(Sp.Pages.most(), _); c), Equal.trans(Nat, Nat.add(n, 1n+i), 1n+Nat.add(n, i), r, K.add.succ(n, i), sum), far, (%Me0.wrote.end(f, y, v) : Sp.Le(Nat.add(r, e), _); top), (%Me0.wrote.end(f, y, v) : Sp.Le(Nat.add(r, x), _); hi),
          Am.row.out(rest, ps, Nt.Flat.ws(f), 1n+Nat.add(i, e), Nat.add(n, 1n+Nat.add(i, e)), 1n+Nat.add(i, e), K.le.refl(1n+Nat.add(i, e)), K.le.refl(Nat.add(n, 1n+Nat.add(i, e))),
            (Me0.move.apart(i, x, n, e, r, le, ir, far), Unit{}), more), steps),
        +z => h => move.goes(own9, s, q, e, x, i, r, v, f, fs, z, found, hf, c,
          L.le.inside(i, r, e, end, ir, top),
          L.le.inside(i, r, x, end, ir, hi),
          L.tr(1n+i, r, end, ir, L.tr(r, Nat.add(r, x), end, K.le.add(r, x), hi)), M.ne.lt(i, r, ir), has, h))

def Cells(+own9: Gv9.Low, +s: Nt.State, w: List<&2, Nt.Wd>, +a: Nat) -> Data:
  match w:
    case Nil{}:
      Unit
    case Con{+v, rest}:
      Sp.And(Sp.And({Nt.Nat.fits(a) == True{} : Bool}, {Gv9.State.at(own9, s, a) == Some{v} : Maybe<&2, Nt.Wd>}), Cells(own9, s, rest, 1n+a))

def Val(+own9: Gv9.Low, +s: Nt.State, +v: Nt.Wd, +w: List<&2, Nt.Wd>) -> Data:
  Sp.Alt(Sp.And({Nt.Test.run(Nt.Test.ptr{}, v, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, {w == [v] : List<&2, Nt.Wd>}),
    Hp.Ex(Nt.Cell, t => Hp.Ex(Bool, d => Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({v == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Sp.And(Sp.And(Sp.Le(2n, a), {Nt.Nat.fits(a) == True{} : Bool}), Cells(own9, s, w, a))))))))

def at.moves(+own9: Gv9.Low, +s: Nt.State, +t: Nt.State, +a: Nat, +lo: Sp.Le(2n, a), h: As.Moves(s, t)) -> {Gv9.State.at(own9, t, a) == Gv9.State.at(own9, s, a) : Maybe<&2, Nt.Wd>}:
  at.with(own9, s, t, a, lo, h)

def cells.moves(+own9: Gv9.Low, +s: Nt.State, +t: Nt.State, w: List<&2, Nt.Wd>, +a: Nat, +lo: Sp.Le(2n, a), +mv: As.Moves(s, t), h: Cells(own9, s, w, a)) -> Cells(own9, t, w, a):
  match w h:
    case Nil{} _:
      Unit{}
    case Con{+v, +rest} Tuple{Tuple{f, e}, more}:
      ((f, Equal.trans(Maybe<&2, Nt.Wd>, Gv9.State.at(own9, t, a), Gv9.State.at(own9, s, a), Some{v}, at.moves(own9, s, t, a, lo, mv), e)), cells.moves(own9, s, t, rest, 1n+a, L.lin([a], L.C{2n}, L.P{L.C{1n}, L.V{0n}}, [L.F{L.C{2n}, L.V{0n}}], (lo, Unit{}), {==}), mv, more))

def val.moves(+own9: Gv9.Low, +s: Nt.State, +t: Nt.State, +v: Nt.Wd, +w: List<&2, Nt.Wd>, +mv: As.Moves(s, t), h: Val(own9, s, v, w)) -> Val(own9, t, v, w):
  match h:
    case Inl{x}:
      Inl{x}
    case Inr{Tuple{+u, Tuple{+d, Tuple{+a, Tuple{+ou, Tuple{e, Tuple{Tuple{+lo, f}, cs}}}}}}}:
      Inr{(u, (d, (a, (ou, (e, ((lo, f), cells.moves(own9, s, t, w, a, lo, mv, cs)))))))}

def Set.run(+own9: Gv9.Low, +k: Nat, +v: Nt.Wd, +x: Nat, +i: Nat, +r: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.array.put()}, [v, Nt.Wd.adr{x}, Nt.Wd.num{i}, Nt.Wd.num{r}], s, fs)

def Field(+own9: Gv9.Low, +s: Nt.State, +v: Nt.Wd, +x: Nat, +i: Nat, +r: Nat, +y: Nt.Wd) -> Data:
  {Gv9.State.exp(own9, s, Me0.Set.exp(), [v, Nt.Wd.adr{x}, Nt.Wd.num{i}, Nt.Wd.num{r}]) == Some{y} : Maybe<&2, Nt.Wd>}

def set.end(+own9: Gv9.Low, s: Nt.State, +q: Nat, +v: Nt.Wd, +x: Nat, +r: Nat, +fs: List<&2, Nt.Fun>, +found: Me0.Set.found(fs)) -> {Set.run(own9, 1n+q, v, x, r, r, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      D0.fun.run(own9, Rt.Fun.array.put(), q, [v, Nt.Wd.adr{x}, Nt.Wd.num{r}, Nt.Wd.num{r}], Nt.State{m, gs, pages, max, oks}, fs, Nt.Res.ret{Nt.Wd.num{0n}, Nt.State{m, gs, pages, max, oks}}, found, {==},
        Inl{(O.some(Bool, Nat.is_eq(r, r), True{}, K.eq.refl(r)), (Nt.Wd.num{0n}, ({==}, {==})))}, {==})

def set.goes(+own9: Gv9.Low, s: Nt.State, +q: Nat, +v: Nt.Wd, +x: Nat, +i: Nat, +r: Nat, +y: Nt.Wd, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +u: Nt.Res, +found: Me0.Set.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +b: Ao.In(f, Nat.add(i, x)), +j: Sp.Le(1n+i, A.Flat.end(f)), +ne: {Nat.is_eq(i, r) == False{} : Bool}, +field: Field(own9, s, v, x, i, r, y), h: {Set.run(own9, q, v, x, 1n+i, r, Ao.With(s, Ao.Wrote(f, Nat.add(i, x), y)), fs) == u : Nt.Res}) ->
  {Set.run(own9, 1n+q, v, x, i, r, s, fs) == u : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s1 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +end = A.Flat.end(f)
      +ax = {Ao.plus(x, i, Nat.add(i, x), {==}, Ft.below(Nat.add(i, x), end, c, K.le.trans(Nat.add(i, x), 1n+Nat.add(i, x), end, L.le.up(1n, Nat.add(i, x)), b))) : {Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{x}, Nt.Wd.num{i}) == Some{Nt.Wd.adr{Nat.add(i, x)}} : Maybe<&2, Nt.Wd>}}
      D0.fun.run(own9, Rt.Fun.array.put(), q, [v, Nt.Wd.adr{x}, Nt.Wd.num{i}, Nt.Wd.num{r}], s1, fs, u, found, {==},
        Inr{(O.some(Bool, Nat.is_eq(i, r), False{}, ne), (y, (Ao.With(s1, Ao.Wrote(f, Nat.add(i, x), y)), (field, (Ao.store(s1, f, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{x}, Nt.Wd.num{i}), Nat.add(i, x), y, hf, ax, b),
            ([v, Nt.Wd.adr{x}, Nt.Wd.num{1n+i}, Nt.Wd.num{r}], (Ao.cons(Some{v}, v, Nt.Wds.cons(Some{Nt.Wd.adr{x}}, Nt.Wds.cons(Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{i}, Nt.Wd.num{1n}), Some{[Nt.Wd.num{r}]})), [Nt.Wd.adr{x}, Nt.Wd.num{1n+i}, Nt.Wd.num{r}], {==},
                Ao.cons(Some{Nt.Wd.adr{x}}, Nt.Wd.adr{x}, Nt.Wds.cons(Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{i}, Nt.Wd.num{1n}), Some{[Nt.Wd.num{r}]}), [Nt.Wd.num{1n+i}, Nt.Wd.num{r}], {==},
                  Ao.cons(Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{i}, Nt.Wd.num{1n}), Nt.Wd.num{1n+i}, Some{[Nt.Wd.num{r}]}, [Nt.Wd.num{r}], Ao.add(i, 1n, 1n+i, {==}, Ft.below(1n+i, end, c, j)), {==}))), h)))))))}, {==})

def field.cell(+own9: Gv9.Low, s: Nt.State, +t: Nt.Cell, +d: Bool, +ou: Bool, +a: Nat, +x: Nat, +i: Nat, +r: Nat, +y: Nt.Wd, +fa: {Nt.Nat.fits(a) == True{} : Bool}, +fi: {Nt.Nat.fits(Nat.add(i, a)) == True{} : Bool}, h: {Gv9.State.at(own9, s, Nat.add(i, a)) == Some{y} : Maybe<&2, Nt.Wd>}) -> Field(own9, s, Nt.Wd.ptr{t, d, a, ou}, x, i, r, y):
  match s:
    case Nt.State{+m, _, +pages, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.adr{}, Nt.Wd.ptr{t, d, a, ou}, Nt.Wd.none{}), Some{Nt.Wd.num{i}}), Some{Nt.Wd.adr{Nat.add(i, a)}},
        Ao.op.at(Nt.Op.plus{}, Nt.Op.run(Nt.Op.adr{}, Nt.Wd.ptr{t, d, a, ou}, Nt.Wd.none{}), Some{Nt.Wd.num{i}}, Nt.Wd.adr{a}, Nt.Wd.num{i}, Some{Nt.Wd.adr{Nat.add(i, a)}}, O.fit.yes(Nt.Wd.adr{a}, Nt.Nat.fits(a), fa), {==}, Ao.plus(a, i, Nat.add(i, a), {==}, fi))) :
        {Gv9.Exp.load.run(own9, m, pages, _, 0n) == Some{y} : Maybe<&2, Nt.Wd>}
      h

def field.one(+own9: Gv9.Low, s: Nt.State, +v: Nt.Wd, +x: Nat, +i: Nat, +r: Nat, h: {Nt.Test.run(Nt.Test.ptr{}, v, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> Field(own9, s, v, x, i, r, v):
  match s:
    case Nt.State{+m, _, +pages, _, _}:
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.ptr{}, v, Nt.Wd.none{}), Some{False{}}, h) :
        {Nt.Exp.if.run(_, Gv9.Exp.load.run(own9, m, pages, Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.adr{}, v, Nt.Wd.none{}), Some{Nt.Wd.num{i}}), 0n), Some{v}) == Some{v} : Maybe<&2, Nt.Wd>}
      {==}

def set.cell(+own9: Gv9.Low, k: Nat, w: List<&2, Nt.Wd>, +t: Nt.Cell, +d: Bool, +ou: Bool, +a: Nat, +x: Nat, +i: Nat, +r: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Set.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +lo: Sp.Le(2n, a), +fa: {Nt.Nat.fits(a) == True{} : Bool}, +sum: {Nat.add(Nv.Wds.length(w), i) == r : Nat}, +hi: Sp.Le(Nat.add(r, x), A.Flat.end(f)), +in: Cells(own9, s, w, Nat.add(i, a)), +steps: Sp.Le(1n+Nv.Wds.length(w), k)) ->
  Me0.Did(s, f, Au.Row.puts(w, Nat.add(i, x)), Set.run(own9, k, Nt.Wd.ptr{t, d, a, ou}, x, i, r, s, fs)):
  match k w in:
    case 0n +w0 _:
      K.ff(Me0.Did(s, f, Au.Row.puts(w0, Nat.add(i, x)), Set.run(own9, 0n, Nt.Wd.ptr{t, d, a, ou}, x, i, r, s, fs)), steps)
    case 1n+(+q) Nil{} _:
      %sum : Me0.Did(s, f, Nil{}, Set.run(own9, 1n+q, Nt.Wd.ptr{t, d, a, ou}, x, i, _, s, fs))
      Me0.did.none(s, f, Set.run(own9, 1n+q, Nt.Wd.ptr{t, d, a, ou}, x, i, i, s, fs), hf, set.end(own9, s, q, Nt.Wd.ptr{t, d, a, ou}, x, i, fs, found))
    case 1n+(+q) Con{+y, +rest} Tuple{Tuple{+fi, +has}, +more}:
      +n = Nv.Wds.length(rest)
      +end = A.Flat.end(f)
      +z = Nat.add(i, x)
      +g = Ao.Wrote(f, z, y)
      +v = {Nt.Wd.ptr{t, d, a, ou} : Nt.Wd}
      +le = {L.le.eq(1n+Nat.add(n, i), r, sum) : Sp.Le(1n+Nat.add(n, i), r)}
      +ir = {L.le.skip(1n, n, i, r, le) : Sp.Le(1n+i, r)}
      Me0.did.step(s, f, z, y, Au.Row.puts(rest, 1n+z), Set.run(own9, q, v, x, 1n+i, r, Ao.With(s, g), fs), Set.run(own9, 1n+q, v, x, i, r, s, fs),
        set.cell(own9, q, rest, t, d, ou, a, x, 1n+i, r, Ao.With(s, g), g, fs, found, Ao.flat.with(s, g), (%Me0.wrote.end(f, z, y) : Ft.Cap(Sp.Pages.most(), _); c), lo, fa, Equal.trans(Nat, Nat.add(n, 1n+i), 1n+Nat.add(n, i), r, K.add.succ(n, i), sum), (%Me0.wrote.end(f, z, y) : Sp.Le(Nat.add(r, x), _); hi),
          cells.moves(own9, s, Ao.With(s, g), rest, 1n+Nat.add(i, a), L.lin([a, i], L.C{2n}, L.P{L.C{1n}, L.P{L.V{1n}, L.V{0n}}}, [L.F{L.C{2n}, L.V{0n}}], (lo, Unit{}), {==}), As.moves.with(s, g), more), steps),
        +o => h => set.goes(own9, s, q, v, x, i, r, y, f, fs, o, found, hf, c,
          L.le.inside(i, r, x, end, ir, hi),
          L.tr(1n+i, r, end, ir, L.tr(r, Nat.add(r, x), end, K.le.add(r, x), hi)), M.ne.lt(i, r, ir), field.cell(own9, s, t, d, ou, a, x, i, r, y, fa, fi, has), h))

def set.one(+own9: Gv9.Low, +q: Nat, +v: Nt.Wd, +x: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Set.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +hi: Sp.Le(1n+x, A.Flat.end(f)),
  h: {Nt.Test.run(Nt.Test.ptr{}, v, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> Me0.Did(s, f, Au.Row.puts([v], x), Set.run(own9, 2n+q, v, x, 0n, 1n, s, fs)):
  +g = Ao.Wrote(f, x, v)
  Me0.did.step(s, f, x, v, Nil{}, Set.run(own9, 1n+q, v, x, 1n, 1n, Ao.With(s, g), fs), Set.run(own9, 2n+q, v, x, 0n, 1n, s, fs), Me0.did.none(Ao.With(s, g), g, Set.run(own9, 1n+q, v, x, 1n, 1n, Ao.With(s, g), fs), Ao.flat.with(s, g), set.end(own9, Ao.With(s, g), q, v, x, 1n, fs, found)),
    +o => e => set.goes(own9, s, 1n+q, v, x, 0n, 1n, v, f, fs, o, found, hf, c, hi, L.lin([x, A.Flat.end(f)], L.C{1n}, L.V{1n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], (hi, Unit{}), {==}), {==}, field.one(own9, s, v, x, 0n, 1n, h), e))

def set.one.go(+own9: Gv9.Low, k: Nat, +v: Nt.Wd, +x: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Set.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +hi: Sp.Le(1n+x, A.Flat.end(f)), +steps: Sp.Le(2n, k),
  h: {Nt.Test.run(Nt.Test.ptr{}, v, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> Me0.Did(s, f, Au.Row.puts([v], x), Set.run(own9, k, v, x, 0n, 1n, s, fs)):
  match k:
    case 0n:
      K.ff(Me0.Did(s, f, Au.Row.puts([v], x), Set.run(own9, 0n, v, x, 0n, 1n, s, fs)), steps)
    case 1n:
      K.ff(Me0.Did(s, f, Au.Row.puts([v], x), Set.run(own9, 1n, v, x, 0n, 1n, s, fs)), steps)
    case 2n+(+q):
      set.one(own9, q, v, x, s, f, fs, found, hf, c, hi, h)

def set.run(+own9: Gv9.Low, k: Nat, +v: Nt.Wd, +w: List<&2, Nt.Wd>, +x: Nat, +r: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Set.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +len: {Nv.Wds.length(w) == r : Nat}, +hi: Sp.Le(Nat.add(r, x), A.Flat.end(f)), +steps: Sp.Le(1n+r, k), +h: Val(own9, s, v, w)) -> Me0.Did(s, f, Au.Row.puts(w, x), Set.run(own9, k, v, x, 0n, r, s, fs)):
  match h:
    case Inr{Tuple{+t, Tuple{+d, Tuple{+a, Tuple{+ou, Tuple{+e, Tuple{Tuple{+lo, +fa}, +cs}}}}}}}:
      %Equal.sym(Nt.Wd, v, Nt.Wd.ptr{t, d, a, ou}, e) : Me0.Did(s, f, Au.Row.puts(w, x), Set.run(own9, k, _, x, 0n, r, s, fs))
      +n = Nv.Wds.length(w)
      set.cell(own9, k, w, t, d, ou, a, x, 0n, r, s, f, fs, found, hf, c, lo, fa, Equal.trans(Nat, Nat.add(n, 0n), n, r, K.add.zero(n), len), hi, cs, (%Equal.sym(Nat, n, r, len) : Sp.Le(1n+_, k); steps))
    case Inl{Tuple{+np, +e}}:
      +l = {(%e : {Nv.Wds.length(_) == r : Nat}; len) : {1n == r : Nat}}
      %Equal.sym(List<&2, Nt.Wd>, w, [v], e) : Me0.Did(s, f, Au.Row.puts(_, x), Set.run(own9, k, v, x, 0n, r, s, fs))
      %l : Me0.Did(s, f, Au.Row.puts([v], x), Set.run(own9, k, v, x, 0n, _, s, fs))
      set.one.go(own9, k, v, x, s, f, fs, found, hf, c, (%Equal.sym(Nat, 1n, r, l) : Sp.Le(Nat.add(_, x), A.Flat.end(f)); hi), (%Equal.sym(Nat, 1n, r, l) : Sp.Le(1n+_, k); steps), np)
