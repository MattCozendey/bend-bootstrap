# arr_fill.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ./plain_gc_does.bend as D0
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../../Compiler/Runtime/proofs/arr_fill.bend as Me0
import ../../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ./plain_arr_row.bend as Aw0
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/arr_state.bend as As
import ../../../../../Compiler/Runtime/proofs/arr_push.bend as Au
import ../../../../../Compiler/Runtime/proofs/arr_row.bend as Aw
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/arr_mem.bend as Am
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../../Compiler/Runtime/proofs/arr_tree.bend as At
import ./plain_arr_get.bend as Ag0
import ../../../../../Compiler/Runtime/proofs/arr_get.bend as Ag
import ../../../../../Compiler/Runtime/proofs/arr_els.bend as Ae
import ../../../../../Compiler/Runtime/proofs/arr_look.bend as Al
import ../../../../../Compiler/Runtime/proofs/arr_cell.bend as Ac

def Fill.run(+own9: Ow.Own, +k: Nat, +v: Nt.Wd, +a: Nat, +e: Nat, +r: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.array.fill()}, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], s, fs)

def fill.end(+own9: Ow.Own, s: Nt.State, +q: Nat, +v: Nt.Wd, +a: Nat, +r: Nat, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}) -> {Fill.run(own9, 1n+q, v, a, a, r, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      D0.fun.run(own9, Rt.Fun.array.fill(), q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{a}, Nt.Wd.num{r}], Nt.State{m, gs, pages, max, oks}, fs, Nt.Res.ret{Nt.Wd.num{0n}, Nt.State{m, gs, pages, max, oks}}, found, {==},
        Inl{(O.some(Bool, Nat.is_eq(a, a), True{}, K.eq.refl(a)), (Nt.Wd.num{0n}, ({==}, {==})))}, {==})

def fill.does(+own9: Ow.Own, s: Nt.State, +q: Nat, +v: Nt.Wd, +a: Nat, +e: Nat, +r: Nat, +fs: List<&2, Nt.Fun>, +u: Nt.Res, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>},
  +ne: {Nat.is_eq(a, e) == False{} : Bool}, h: D0.Does(own9, Me0.Fill.after(), q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], s, fs, u)) -> {Fill.run(own9, 1n+q, v, a, e, r, s, fs) == u : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      D0.fun.run(own9, Rt.Fun.array.fill(), q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], Nt.State{m, gs, pages, max, oks}, fs, u, found, {==},
        Inr{(O.some(Bool, Nat.is_eq(a, e), False{}, ne), h)}, {==})

def go.does(+own9: Ow.Own, s: Nt.State, +q: Nat, +v: Nt.Wd, +a: Nat, +e: Nat, +r: Nat, +k: Nat, +fs: List<&2, Nt.Fun>, +fa: {Nt.Nat.fits(Nat.add(k, a)) == True{} : Bool}) ->
  D0.Does(own9, Me0.Fill.go(k), q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], s, fs, Fill.run(own9, q, v, Nat.add(k, a), e, r, s, fs)):
  match s:
    case Nt.State{_, _, _, _, _}:
      +an = Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{k})
      ([v, Nt.Wd.adr{Nat.add(k, a)}, Nt.Wd.adr{e}, Nt.Wd.num{r}], (Ao.cons(Some{v}, v, Nt.Wds.cons(an, Some{[Nt.Wd.adr{e}, Nt.Wd.num{r}]}), [Nt.Wd.adr{Nat.add(k, a)}, Nt.Wd.adr{e}, Nt.Wd.num{r}], {==},
        Ao.cons(an, Nt.Wd.adr{Nat.add(k, a)}, Some{[Nt.Wd.adr{e}, Nt.Wd.num{r}]}, [Nt.Wd.adr{e}, Nt.Wd.num{r}], Ao.plus(a, k, Nat.add(k, a), {==}, fa), {==})), {==}))

def slow.does(+own9: Ow.Own, s: Nt.State, t1: Nt.State, +q: Nat, +v: Nt.Wd, +a: Nat, +e: Nat, +r: Nat, +fs: List<&2, Nt.Fun>, +fa: {Nt.Nat.fits(Nat.add(r, a)) == True{} : Bool},
  +put: {Aw0.Set.run(own9, q, v, a, 0n, r, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, t1} : Nt.Res}) -> D0.Does(own9, Me0.Fill.slow(), q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], s, fs, Fill.run(own9, q, v, Nat.add(r, a), e, r, t1, fs)):
  match s t1:
    case Nt.State{_, _, _, _, _} Nt.State{+m1, +gs1, +pages1, +max1, +oks1}:
      +an = Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{r})
      ([v, Nt.Wd.adr{a}, Nt.Wd.num{0n}, Nt.Wd.num{r}], (Nt.Wd.num{0n}, (Nt.State{m1, gs1, pages1, max1, oks1}, ({==}, (put,
        ([v, Nt.Wd.adr{Nat.add(r, a)}, Nt.Wd.adr{e}, Nt.Wd.num{r}], (Ao.cons(Some{v}, v, Nt.Wds.cons(an, Some{[Nt.Wd.adr{e}, Nt.Wd.num{r}]}), [Nt.Wd.adr{Nat.add(r, a)}, Nt.Wd.adr{e}, Nt.Wd.num{r}], {==},
          Ao.cons(an, Nt.Wd.adr{Nat.add(r, a)}, Some{[Nt.Wd.adr{e}, Nt.Wd.num{r}]}, [Nt.Wd.adr{e}, Nt.Wd.num{r}], Ao.plus(a, r, Nat.add(r, a), {==}, fa), {==})), {==})))))))

def after.ptr(+own9: Ow.Own, s: Nt.State, +q: Nat, +t: Nt.Cell, +d: Bool, +ou: Bool, +b: Nat, +a: Nat, +e: Nat, +r: Nat, +fs: List<&2, Nt.Fun>, +u: Nt.Res,
  h: D0.Does(own9, Me0.Fill.rows(), q, [Nt.Wd.ptr{t, d, b, ou}, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], s, fs, u)) -> D0.Does(own9, Me0.Fill.after(), q, [Nt.Wd.ptr{t, d, b, ou}, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], s, fs, u):
  match s:
    case Nt.State{_, _, _, _, _}:
      Inl{({==}, h)}

def after.one(+own9: Ow.Own, s: Nt.State, +q: Nat, +v: Nt.Wd, +a: Nat, +e: Nat, +r: Nat, +fs: List<&2, Nt.Fun>, +u: Nt.Res, +np: {Nt.Test.run(Nt.Test.ptr{}, v, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  h: D0.Does(own9, Me0.Fill.scalar(), q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], s, fs, u)) -> D0.Does(own9, Me0.Fill.after(), q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], s, fs, u):
  match s:
    case Nt.State{_, _, _, _, _}:
      Inr{(np, h)}

def rows.hit(+own9: Ow.Own, s: Nt.State, +q: Nat, +v: Nt.Wd, +a: Nat, +e: Nat, +k: Nat, +fs: List<&2, Nt.Fun>, +u: Nt.Res, +lo: Sp.Le(1n, k), +hi: Sp.Le(k, 8n),
  h: D0.Does(own9, Rt.Fill.row(k, 0n, Rt.L(0n), Rt.L(1n), Me0.Fill.go(k)), q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{k}], s, fs, u)) -> D0.Does(own9, Me0.Fill.rows(), q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{k}], s, fs, u):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      match k:
        case 0n:
          K.ff(D0.Does(own9, Me0.Fill.rows(), q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{0n}], Nt.State{m, gs, pages, max, oks}, fs, u), lo)
        case 1n:
          Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, h)})})})})}
        case 2n:
          Inr{({==}, Inl{({==}, h)})}
        case 3n:
          Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, h)})})})}
        case 4n:
          Inr{({==}, Inr{({==}, Inl{({==}, h)})})}
        case 5n:
          Inl{({==}, h)}
        case 6n:
          Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, h)})})})})})}
        case 7n:
          Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, h)})})})})})})}
        case 8n:
          Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, h)})})})})})})})}
        case 9n+(+p):
          K.ff(D0.Does(own9, Me0.Fill.rows(), q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{9n+p}], Nt.State{m, gs, pages, max, oks}, fs, u), hi)

def rows.miss(+own9: Ow.Own, s: Nt.State, +q: Nat, +v: Nt.Wd, +a: Nat, +e: Nat, +r: Nat, +fs: List<&2, Nt.Fun>, +u: Nt.Res, +ge: Sp.Le(9n, r),
  h: D0.Does(own9, Me0.Fill.slow(), q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], s, fs, u)) -> D0.Does(own9, Me0.Fill.rows(), q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], s, fs, u):
  match s:
    case Nt.State{_, _, _, _, _}:
      Inr{(Me0.ne.big(r, 5n, ge, {==}), Inr{(Me0.ne.big(r, 2n, ge, {==}), Inr{(Me0.ne.big(r, 4n, ge, {==}), Inr{(Me0.ne.big(r, 3n, ge, {==}), Inr{(Me0.ne.big(r, 1n, ge, {==}), Inr{(Me0.ne.big(r, 6n, ge, {==}), Inr{(Me0.ne.big(r, 7n, ge, {==}), Inr{(Me0.ne.big(r, 8n, ge, {==}), h)})})})})})})})}

def put.does(+own9: Ow.Own, s: Nt.State, +x: Nt.Exp, +j: Nat, +y: Nt.Wd, +d0: Nt.Ins, +q: Nat, +v: Nt.Wd, +a: Nat, +e: Nat, +r: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, -u: Nt.Res, +hf: {Nt.State.flat(s) == f : Nt.Wd},
  +fz: {Nt.Nat.fits(Nat.add(j, a)) == True{} : Bool}, +in: Ao.In(f, Nat.add(j, a)), +hx: {Gv9.State.exp(own9, s, x, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}]) == Some{y} : Maybe<&2, Nt.Wd>},
  h: D0.Does(own9, d0, q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], Ao.With(s, Ao.Wrote(f, Nat.add(j, a), y)), fs, u)) -> D0.Does(own9, Rt.Put(Rt.Plus(Rt.L(1n), Rt.N(j)), x, d0), q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], s, fs, u):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +z = Nat.add(j, a)
      (y, (Ao.With(s0, Ao.Wrote(f, z, y)), (hx, (Ao.store(s0, f, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{j}), z, y, hf, Ao.plus(a, j, z, {==}, fz), in), h))))

def exp.v(+own9: Ow.Own, s: Nt.State, +v: Nt.Wd, +a: Nat, +e: Nat, +r: Nat) -> {Gv9.State.exp(own9, s, Rt.L(0n), [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}]) == Some{v} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}

def field.row(+own9: Ow.Own, s: Nt.State, +t: Nt.Cell, +d: Bool, +ou: Bool, +b: Nat, +a: Nat, +e: Nat, +r: Nat, +j: Nat, +y: Nt.Wd, +fb: {Nt.Nat.fits(b) == True{} : Bool}, +fy: {Nt.Nat.fits(Nat.add(j, b)) == True{} : Bool},
  h: {Gv9.State.at(own9, s, Nat.add(j, b)) == Some{y} : Maybe<&2, Nt.Wd>}) -> {Gv9.State.exp(own9, s, Nt.Exp.load{Rt.Plus(Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), Rt.N(j)), 0n}, [Nt.Wd.ptr{t, d, b, ou}, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}]) == Some{y} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{+m, _, +pages, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.adr{}, Nt.Wd.ptr{t, d, b, ou}, Nt.Wd.none{}), Some{Nt.Wd.num{j}}), Some{Nt.Wd.adr{Nat.add(j, b)}},
        Ao.op.at(Nt.Op.plus{}, Nt.Op.run(Nt.Op.adr{}, Nt.Wd.ptr{t, d, b, ou}, Nt.Wd.none{}), Some{Nt.Wd.num{j}}, Nt.Wd.adr{b}, Nt.Wd.num{j}, Some{Nt.Wd.adr{Nat.add(j, b)}}, O.fit.yes(Nt.Wd.adr{b}, Nt.Nat.fits(b), fb), {==}, Ao.plus(b, j, Nat.add(j, b), {==}, fy))) :
        {Gv9.Exp.load.run(own9, m, pages, _, 0n) == Some{y} : Maybe<&2, Nt.Wd>}
      h

def Row.did(+own9: Ow.Own, w: List<&2, Nt.Wd>, +j: Nat, +t: Nt.Cell, +d: Bool, +ou: Bool, +b: Nat, +a: Nat, +e: Nat, +r: Nat, +c0: Nt.Ins, +q: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, -g: Nt.State -> Nt.Res) -> Data:
  Hp.Ex(Nt.State, t1 => Sp.And(As.Moves(s, t1), Sp.And(Aw.Has(f, Au.Row.puts(w, Nat.add(j, a)), Nt.State.flat(t1)),
    D0.Does(own9, Rt.Fill.row(Nv.Wds.length(w), j, Rt.L(0n), Rt.L(1n), c0), q, [Nt.Wd.ptr{t, d, b, ou}, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], s, fs, g(t1)))))

def row.cons(+own9: Ow.Own, +y: Nt.Wd, +rest: List<&2, Nt.Wd>, +j: Nat, +t: Nt.Cell, +d: Bool, +ou: Bool, +b: Nat, +a: Nat, +e: Nat, +r: Nat, +c0: Nt.Ins, +q: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, -g: Nt.State -> Nt.Res,
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +fb: {Nt.Nat.fits(b) == True{} : Bool}, +fy: {Nt.Nat.fits(Nat.add(j, b)) == True{} : Bool}, +at: {Gv9.State.at(own9, s, Nat.add(j, b)) == Some{y} : Maybe<&2, Nt.Wd>},
  +fz: {Nt.Nat.fits(Nat.add(j, a)) == True{} : Bool}, +inz: Ao.In(f, Nat.add(j, a)), +ih: Row.did(own9, rest, 1n+j, t, d, ou, b, a, e, r, c0, q, Ao.With(s, Ao.Wrote(f, Nat.add(j, a), y)), Ao.Wrote(f, Nat.add(j, a), y), fs, g)) ->
  Row.did(own9, Con{y, rest}, j, t, d, ou, b, a, e, r, c0, q, s, f, fs, g):
  (+t1, (+mv, (+has, +does))) = ih
  +g1 = Ao.Wrote(f, Nat.add(j, a), y)
  (t1, (As.moves.trans(s, Ao.With(s, g1), t1, As.moves.with(s, g1), mv), (has, put.does(own9, s, Nt.Exp.load{Rt.Plus(Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), Rt.N(j)), 0n}, j, y, Rt.Fill.row(Nv.Wds.length(rest), 1n+j, Rt.L(0n), Rt.L(1n), c0), q, Nt.Wd.ptr{t, d, b, ou}, a, e, r, f, fs, g(t1),
    hf, fz, inz, field.row(own9, s, t, d, ou, b, a, e, r, j, y, fb, fy, at), does))))

def row.does(+own9: Ow.Own, w: List<&2, Nt.Wd>, +j: Nat, +t: Nt.Cell, +d: Bool, +ou: Bool, +b: Nat, +a: Nat, +e: Nat, +r: Nat, +c0: Nt.Ins, +q: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, -g: Nt.State -> Nt.Res,
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +lo: Sp.Le(2n, b), +fb: {Nt.Nat.fits(b) == True{} : Bool},
  +hi: Sp.Le(Nat.add(Nv.Wds.length(w), Nat.add(j, a)), A.Flat.end(f)), +in: Aw0.Cells(own9, s, w, Nat.add(j, b)), h: @+x: Nt.State -> D0.Does(own9, c0, q, [Nt.Wd.ptr{t, d, b, ou}, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], x, fs, g(x))) ->
  Row.did(own9, w, j, t, d, ou, b, a, e, r, c0, q, s, f, fs, g):
  match w in:
    case Nil{} _:
      (s, (As.moves.refl(s), (Me0.has.none(s, f, hf), h(s))))
    case Con{+y, +rest} Tuple{Tuple{+fy, +at}, +more}:
      +n = Nv.Wds.length(rest)
      +end = A.Flat.end(f)
      +z = Nat.add(j, a)
      +g1 = Ao.Wrote(f, z, y)
      +s1 = Ao.With(s, g1)
      +inz = {L.le.skip(1n, n, z, end, hi) : Ao.In(f, z)}
      +fz = {Ft.below(z, end, c, L.lin([n, z, end], L.V{1n}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (hi, Unit{}), {==})) : {Nt.Nat.fits(z) == True{} : Bool}}
      +hi1 = {(%Aw.wrote.end(f, z, y) : Sp.Le(Nat.add(n, Nat.add(1n+j, a)), _); L.lin([n, z, end], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (hi, Unit{}), {==})) : Sp.Le(Nat.add(n, Nat.add(1n+j, a)), A.Flat.end(g1))}
      +lo1 = {L.lin([b, j], L.C{2n}, L.P{L.C{1n}, L.P{L.V{1n}, L.V{0n}}}, [L.F{L.C{2n}, L.V{0n}}], (lo, Unit{}), {==}) : Sp.Le(2n, 1n+Nat.add(j, b))}
      row.cons(own9, y, rest, j, t, d, ou, b, a, e, r, c0, q, s, f, fs, g, hf, fb, fy, at, fz, inz,
        row.does(own9, rest, 1n+j, t, d, ou, b, a, e, r, c0, q, s1, g1, fs, g, Ao.flat.with(s, g1), (%Aw.wrote.end(f, z, y) : Ft.Cap(Sp.Pages.most(), _); c), lo, fb, hi1,
          Aw0.cells.moves(own9, s, s1, rest, 1n+Nat.add(j, b), lo1, As.moves.with(s, g1), more), h))

def Stepped(+own9: Ow.Own, +q: Nat, +v: Nt.Wd, +a: Nat, +b: Nat, +e: Nat, +r: Nat, +s: Nt.State, +f: Nt.Wd, +ps: List<&2, Am.Put>, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Nt.State, t1 => Sp.And(As.Moves(s, t1), Sp.And(Aw.Has(f, ps, Nt.State.flat(t1)), {Fill.run(own9, 1n+q, v, a, e, r, s, fs) == Fill.run(own9, q, v, b, e, r, t1, fs) : Nt.Res})))

def ptr.rows(+own9: Ow.Own, +q: Nat, +w: A.Row(), +a: Nat, +e: Nat, +r: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +fd: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>},
  +len: {Nv.Wds.length(w) == r : Nat}, +one: Sp.Le(1n, r), +ne: {Nat.is_eq(a, e) == False{} : Bool}, +t: Nt.Cell, +d: Bool, +ou: Bool, +b: Nat, +le8: Sp.Le(r, 8n),
  +x: Row.did(own9, w, 0n, t, d, ou, b, a, e, r, Me0.Fill.go(r), q, s, f, fs, y => Fill.run(own9, q, Nt.Wd.ptr{t, d, b, ou}, Nat.add(r, a), e, r, y, fs))) -> Stepped(own9, q, Nt.Wd.ptr{t, d, b, ou}, a, Nat.add(r, a), e, r, s, f, Au.Row.puts(w, a), fs):
  (+t1, (+mv, (+has, +does))) = x
  +p = {Nt.Wd.ptr{t, d, b, ou} : Nt.Wd}
  +u = Fill.run(own9, q, p, Nat.add(r, a), e, r, t1, fs)
  +row = {(%len : D0.Does(own9, Rt.Fill.row(_, 0n, Rt.L(0n), Rt.L(1n), Me0.Fill.go(r)), q, [p, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], s, fs, u); does) : D0.Does(own9, Rt.Fill.row(r, 0n, Rt.L(0n), Rt.L(1n), Me0.Fill.go(r)), q, [p, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], s, fs, u)}
  (t1, (mv, (has, fill.does(own9, s, q, p, a, e, r, fs, u, fd, ne, after.ptr(own9, s, q, t, d, ou, b, a, e, r, fs, u, rows.hit(own9, s, q, p, a, e, r, fs, u, one, le8, row))))))

def ptr.slow(+own9: Ow.Own, +q: Nat, +w: A.Row(), +a: Nat, +e: Nat, +r: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +fd: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>},
  +ne: {Nat.is_eq(a, e) == False{} : Bool}, +fa: {Nt.Nat.fits(Nat.add(r, a)) == True{} : Bool}, +t: Nt.Cell, +d: Bool, +ou: Bool, +b: Nat, +ge9: Sp.Le(1n+8n, r),
  +x: Aw.Did(s, f, Au.Row.puts(w, a), Aw0.Set.run(own9, q, Nt.Wd.ptr{t, d, b, ou}, a, 0n, r, s, fs))) -> Stepped(own9, q, Nt.Wd.ptr{t, d, b, ou}, a, Nat.add(r, a), e, r, s, f, Au.Row.puts(w, a), fs):
  (+t1, (+e0, (+m1, +h1))) = x
  +p = {Nt.Wd.ptr{t, d, b, ou} : Nt.Wd}
  +u = Fill.run(own9, q, p, Nat.add(r, a), e, r, t1, fs)
  (t1, (m1, (h1, fill.does(own9, s, q, p, a, e, r, fs, u, fd, ne, after.ptr(own9, s, q, t, d, ou, b, a, e, r, fs, u, rows.miss(own9, s, q, p, a, e, r, fs, u, ge9, slow.does(own9, s, t1, q, p, a, e, r, fs, fa, e0)))))))

def ptr.or(+own9: Ow.Own, +q: Nat, +w: A.Row(), +a: Nat, +e: Nat, +r: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Fill.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +len: {Nv.Wds.length(w) == r : Nat}, +one: Sp.Le(1n, r), +ne: {Nat.is_eq(a, e) == False{} : Bool}, +in: Sp.Le(Nat.add(r, a), A.Flat.end(f)), +fa: {Nt.Nat.fits(Nat.add(r, a)) == True{} : Bool}, +steps: Sp.Le(1n+r, q),
  +t: Nt.Cell, +d: Bool, +ou: Bool, +b: Nat, +lo: Sp.Le(2n, b), +fb: {Nt.Nat.fits(b) == True{} : Bool}, +cs: Aw0.Cells(own9, s, w, b), o: Sp.Alt(Sp.Le(r, 8n), Sp.Le(1n+8n, r))) -> Stepped(own9, q, Nt.Wd.ptr{t, d, b, ou}, a, Nat.add(r, a), e, r, s, f, Au.Row.puts(w, a), fs):
  match o:
    case Inl{+le8}:
      ptr.rows(own9, q, w, a, e, r, s, f, fs, L.fst({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}, Aw.Set.found(fs), found), len, one, ne, t, d, ou, b, le8,
        row.does(own9, w, 0n, t, d, ou, b, a, e, r, Me0.Fill.go(r), q, s, f, fs, y => Fill.run(own9, q, Nt.Wd.ptr{t, d, b, ou}, Nat.add(r, a), e, r, y, fs), hf, c, lo, fb,
          (%Equal.sym(Nat, Nv.Wds.length(w), r, len) : Sp.Le(Nat.add(_, a), A.Flat.end(f)); in), cs, +x => go.does(own9, x, q, Nt.Wd.ptr{t, d, b, ou}, a, e, r, r, fs, fa)))
    case Inr{+ge9}:
      ptr.slow(own9, q, w, a, e, r, s, f, fs, L.fst({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}, Aw.Set.found(fs), found), ne, fa, t, d, ou, b, ge9,
        Aw0.set.run(own9, q, Nt.Wd.ptr{t, d, b, ou}, w, a, r, s, f, fs, L.snd({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}, Aw.Set.found(fs), found), hf, c, len, in, steps, Inr{(t, (d, (b, (ou, ({==}, ((lo, fb), cs))))))}))

def ptr.step(+own9: Ow.Own, +q: Nat, +v: Nt.Wd, +w: A.Row(), +a: Nat, +e: Nat, +r: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Fill.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +len: {Nv.Wds.length(w) == r : Nat}, +one: Sp.Le(1n, r), +ne: {Nat.is_eq(a, e) == False{} : Bool}, +in: Sp.Le(Nat.add(r, a), A.Flat.end(f)), +fa: {Nt.Nat.fits(Nat.add(r, a)) == True{} : Bool}, +steps: Sp.Le(1n+r, q),
  +t: Nt.Cell, +d: Bool, +ou: Bool, +b: Nat, +ev: {v == Nt.Wd.ptr{t, d, b, ou} : Nt.Wd}, +lo: Sp.Le(2n, b), +fb: {Nt.Nat.fits(b) == True{} : Bool}, +cs: Aw0.Cells(own9, s, w, b)) -> Stepped(own9, q, v, a, Nat.add(r, a), e, r, s, f, Au.Row.puts(w, a), fs):
  %Equal.sym(Nt.Wd, v, Nt.Wd.ptr{t, d, b, ou}, ev) : Stepped(own9, q, _, a, Nat.add(r, a), e, r, s, f, Au.Row.puts(w, a), fs)
  ptr.or(own9, q, w, a, e, r, s, f, fs, found, hf, c, len, one, ne, in, fa, steps, t, d, ou, b, lo, fb, cs, M.le.or(r, 8n))

def test.one(+own9: Ow.Own, s: Nt.State, +v: Nt.Wd, +a: Nat, +e: Nat) -> {Gv9.State.test(own9, s, Nt.Test.eq{}, Rt.L(3n), Rt.N(1n), [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{1n}]) == Some{True{}} : Maybe<&2, Bool>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}

def test.lt(+own9: Ow.Own, s: Nt.State, +v: Nt.Wd, +a: Nat, +e: Nat, +r: Nat, +f4: {Nt.Nat.fits(4n+a) == True{} : Bool}, +o: Bool, h: {Nt.Test.run(Nt.Test.lt{}, Nt.Wd.adr{e}, Nt.Wd.adr{4n+a}) == Some{o} : Maybe<&2, Bool>}) ->
  {Gv9.State.test(own9, s, Nt.Test.lt{}, Rt.L(2n), Rt.Plus(Rt.L(1n), Rt.N(4n)), [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}]) == Some{o} : Maybe<&2, Bool>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      Ao.test.at(Nt.Test.lt{}, Some{Nt.Wd.adr{e}}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{4n}), Nt.Wd.adr{e}, Nt.Wd.adr{4n+a}, Some{o}, {==}, Ao.plus(a, 4n, 4n+a, {==}, f4), h)

def scalar.one(+own9: Ow.Own, +s: Nt.State, +q: Nat, +v: Nt.Wd, +w: A.Row(), +a: Nat, +e: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}, +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +ew: {w == [v] : List<&2, Nt.Wd>}, +np: {Nt.Test.run(Nt.Test.ptr{}, v, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, +ne: {Nat.is_eq(a, e) == False{} : Bool}, +lo1: Sp.Le(1n+a, e), +lt: Sp.Le(1n+e, 4n+a), +hi: Sp.Le(e, A.Flat.end(f))) ->
  Stepped(own9, q, v, a, Nat.add(1n, a), e, 1n, s, f, Au.Row.puts(w, a), fs):
  +end = A.Flat.end(f)
  +g1 = Ao.Wrote(f, a, v)
  +s1 = Ao.With(s, g1)
  +u = Fill.run(own9, q, v, Nat.add(1n, a), e, 1n, s1, fs)
  +f4 = Ft.near(4n+a, end, c, Me0.one.ask(a, e, end, U32.to_nat(Sp.Ask.most()), lo1, hi, Me0.few.three()))
  +in1 = {K.le.trans(1n+a, e, end, lo1, hi) : Sp.Le(1n+a, end)}
  +d1 = go.does(own9, s1, q, v, a, e, 1n, 1n, fs, Ft.below(1n+a, end, c, in1))
  +d0 = put.does(own9, s, Rt.L(0n), 0n, v, Me0.Fill.go(1n), q, v, a, e, 1n, f, fs, u, hf, Ft.below(a, end, c, L.le.trim(0n, 1n, a, end, {==}, in1)), in1, exp.v(own9, s, v, a, e, 1n), d1)
  +eq = fill.does(own9, s, q, v, a, e, 1n, fs, u, found, ne, after.one(own9, s, q, v, a, e, 1n, fs, u, np, Inl{(test.one(own9, s, v, a, e), Inl{(test.lt(own9, s, v, a, e, 1n, f4, True{}, O.lt.yes(e, 4n+a, lt)), d0)})}))
  (s1, (As.moves.with(s, g1), ((%Equal.sym(List<&2, Nt.Wd>, w, [v], ew) : Aw.Has(f, Au.Row.puts(_, a), Nt.State.flat(s1)); Me0.has.wrote(s, f, a, v)), eq)))

def fill.four(+own9: Ow.Own, +i: Nat, +q: Nat, +v: Nt.Wd, +w: A.Row(), +a: Nat, +e: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}, +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +len: {Nv.Wds.length(w) == 1n : Nat}, +ew: {w == [v] : List<&2, Nt.Wd>}, +np: {Nt.Test.run(Nt.Test.ptr{}, v, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, +ne: {Nat.is_eq(a, e) == False{} : Bool}, +le4: Sp.Le(4n+a, e), +hi: Sp.Le(e, A.Flat.end(f)),
  ih: @+t: Nt.State -> As.Moves(s, t) -> {A.Flat.end(Nt.State.flat(t)) == A.Flat.end(f) : Nat} -> Me0.Ended(1n, t, Nt.State.flat(t), At.Els.all(i, w), 4n+a, Fill.run(own9, q, v, 4n+a, e, 1n, t, fs))) ->
  Me0.Ended(1n, s, f, At.Els.all(4n+i, w), a, Fill.run(own9, 1n+q, v, a, e, 1n, s, fs)):
  +end = A.Flat.end(f)
  +g1 = Ao.Wrote(f, a, v)
  +s1 = Ao.With(s, g1)
  +g2 = Ao.Wrote(g1, 1n+a, v)
  +s2 = Ao.With(s1, g2)
  +g3 = Ao.Wrote(g2, 2n+a, v)
  +s3 = Ao.With(s2, g3)
  +g4 = Ao.Wrote(g3, 3n+a, v)
  +s4 = Ao.With(s3, g4)
  +u = Fill.run(own9, q, v, 4n+a, e, 1n, s4, fs)
  +z = Fill.run(own9, 1n+q, v, a, e, 1n, s, fs)
  +in0 = {L.lin([a, e, end], L.P{L.C{1n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.C{4n}, L.V{0n}}, L.V{1n}}, L.F{L.V{1n}, L.V{2n}}], (le4, (hi, Unit{})), {==}) : Ao.In(f, a)}
  +in1 = {L.lin([a, e, end], L.P{L.C{2n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.C{4n}, L.V{0n}}, L.V{1n}}, L.F{L.V{1n}, L.V{2n}}], (le4, (hi, Unit{})), {==}) : Sp.Le(2n+a, end)}
  +in2 = {L.lin([a, e, end], L.P{L.C{3n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.C{4n}, L.V{0n}}, L.V{1n}}, L.F{L.V{1n}, L.V{2n}}], (le4, (hi, Unit{})), {==}) : Sp.Le(3n+a, end)}
  +in3 = {K.le.trans(4n+a, e, end, le4, hi) : Sp.Le(4n+a, end)}
  +f0 = Ft.below(a, end, c, L.le.trim(0n, 1n, a, end, {==}, in0))
  +f1 = Ft.below(1n+a, end, c, in0)
  +f2 = Ft.below(2n+a, end, c, in1)
  +f3 = Ft.below(3n+a, end, c, in2)
  +f4 = Ft.below(4n+a, end, c, in3)
  +h1 = Ao.flat.with(s, g1)
  +h2 = Ao.flat.with(s1, g2)
  +h3 = Ao.flat.with(s2, g3)
  +h4 = Ao.flat.with(s3, g4)
  +d4 = go.does(own9, s4, q, v, a, e, 1n, 4n, fs, f4)
  +d3 = put.does(own9, s3, Rt.L(0n), 3n, v, Me0.Fill.go(4n), q, v, a, e, 1n, g3, fs, u, h3, f3, (in3 : Ao.In(g3, 3n+a)), exp.v(own9, s3, v, a, e, 1n), d4)
  +d2 = put.does(own9, s2, Rt.L(0n), 2n, v, Rt.Fill.words(1n, 3n, Rt.L(0n), Rt.L(1n), Me0.Fill.go(4n)), q, v, a, e, 1n, g2, fs, u, h2, f2, (in2 : Ao.In(g2, 2n+a)), exp.v(own9, s2, v, a, e, 1n), d3)
  +d1 = put.does(own9, s1, Rt.L(0n), 1n, v, Rt.Fill.words(2n, 2n, Rt.L(0n), Rt.L(1n), Me0.Fill.go(4n)), q, v, a, e, 1n, g1, fs, u, h1, f1, (in1 : Ao.In(g1, 1n+a)), exp.v(own9, s1, v, a, e, 1n), d2)
  +d0 = put.does(own9, s, Rt.L(0n), 0n, v, Rt.Fill.words(3n, 1n, Rt.L(0n), Rt.L(1n), Me0.Fill.go(4n)), q, v, a, e, 1n, f, fs, u, hf, f0, in0, exp.v(own9, s, v, a, e, 1n), d1)
  +eq = fill.does(own9, s, q, v, a, e, 1n, fs, u, found, ne, after.one(own9, s, q, v, a, e, 1n, fs, u, np, Inl{(test.one(own9, s, v, a, e), Inr{(test.lt(own9, s, v, a, e, 1n, f4, False{}, O.lt.no(e, 4n+a, le4)), d0)})}))
  +ew1 = Equal.sym(List<&2, Nt.Wd>, w, [v], ew)
  +w0 = {(%ew1 : Aw.Has(f, Au.Row.puts(_, a), Nt.State.flat(s1)); Me0.has.wrote(s, f, a, v)) : Aw.Has(f, Au.Row.puts(w, a), Nt.State.flat(s1))}
  +w1 = {(%ew1 : Aw.Has(Nt.State.flat(s1), Au.Row.puts(_, 1n+a), Nt.State.flat(s2)); (%Equal.sym(Nt.Wd, Nt.State.flat(s1), g1, h1) : Aw.Has(_, [Am.Put{1n+a, v}], Nt.State.flat(s2)); Me0.has.wrote(s1, g1, 1n+a, v))) : Aw.Has(Nt.State.flat(s1), Au.Row.puts(w, 1n+a), Nt.State.flat(s2))}
  +w2 = {(%ew1 : Aw.Has(Nt.State.flat(s2), Au.Row.puts(_, 2n+a), Nt.State.flat(s3)); (%Equal.sym(Nt.Wd, Nt.State.flat(s2), g2, h2) : Aw.Has(_, [Am.Put{2n+a, v}], Nt.State.flat(s3)); Me0.has.wrote(s2, g2, 2n+a, v))) : Aw.Has(Nt.State.flat(s2), Au.Row.puts(w, 2n+a), Nt.State.flat(s3))}
  +w3 = {(%ew1 : Aw.Has(Nt.State.flat(s3), Au.Row.puts(_, 3n+a), Nt.State.flat(s4)); (%Equal.sym(Nt.Wd, Nt.State.flat(s3), g3, h3) : Aw.Has(_, [Am.Put{3n+a, v}], Nt.State.flat(s4)); Me0.has.wrote(s3, g3, 3n+a, v))) : Aw.Has(Nt.State.flat(s3), Au.Row.puts(w, 3n+a), Nt.State.flat(s4))}
  +m4 = As.moves.trans(s, s1, s4, As.moves.with(s, g1), As.moves.trans(s1, s2, s4, As.moves.with(s1, g2), As.moves.trans(s2, s3, s4, As.moves.with(s2, g3), As.moves.with(s3, g4))))
  +e4 = {Equal.cong(Nt.Wd, Nat, x => A.Flat.end(x), Nt.State.flat(s4), g4, h4) : {A.Flat.end(Nt.State.flat(s4)) == A.Flat.end(f) : Nat}}
  +x4 = ih(s4, m4, e4)
  +x3 = Me0.ended.step(1n, s3, s4, Nt.State.flat(s3), w, At.Els.all(i, w), 3n+a, u, u, len, As.moves.with(s3, g4), w3, x4, +x => h => h)
  +x2 = Me0.ended.step(1n, s2, s3, Nt.State.flat(s2), w, At.Els.all(1n+i, w), 2n+a, u, u, len, As.moves.with(s2, g3), w2, x3, +x => h => h)
  +x1 = Me0.ended.step(1n, s1, s2, Nt.State.flat(s1), w, At.Els.all(2n+i, w), 1n+a, u, u, len, As.moves.with(s1, g2), w1, x2, +x => h => h)
  Me0.ended.step(1n, s, s1, f, w, At.Els.all(3n+i, w), a, u, z, len, As.moves.with(s, g1), w0, x1, +x => h => Equal.trans(Nt.Res, z, u, x, eq, h))

def fill.next(+own9: Ow.Own, +j: Nat, +q: Nat, +v: Nt.Wd, +w: A.Row(), +a: Nat, +e: Nat, +r: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +len: {Nv.Wds.length(w) == r : Nat},
  +one: Stepped(own9, q, v, a, Nat.add(r, a), e, r, s, f, Au.Row.puts(w, a), fs),
  ih: @+t: Nt.State -> As.Moves(s, t) -> {A.Flat.end(Nt.State.flat(t)) == A.Flat.end(f) : Nat} -> Me0.Ended(r, t, Nt.State.flat(t), At.Els.all(j, w), Nat.add(r, a), Fill.run(own9, q, v, Nat.add(r, a), e, r, t, fs))) ->
  Me0.Ended(r, s, f, At.Els.all(1n+j, w), a, Fill.run(own9, 1n+q, v, a, e, r, s, fs)):
  (+t1, (+m1, (+h1, +eq))) = one
  Me0.ended.step(r, s, t1, f, w, At.Els.all(j, w), a, Fill.run(own9, q, v, Nat.add(r, a), e, r, t1, fs), Fill.run(own9, 1n+q, v, a, e, r, s, fs), len, m1, h1, ih(t1, m1, Aw.has.end(f, Nt.State.flat(t1), Au.Row.puts(w, a), h1)),
    +x => h => Equal.trans(Nt.Res, Fill.run(own9, 1n+q, v, a, e, r, s, fs), Fill.run(own9, q, v, Nat.add(r, a), e, r, t1, fs), x, eq, h))

def fill.ptr(+own9: Ow.Own, +j: Nat, +q: Nat, +v: Nt.Wd, +w: A.Row(), +a: Nat, +e: Nat, +r: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Fill.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +len: {Nv.Wds.length(w) == r : Nat}, +one: Sp.Le(1n, r), +sum: {Nat.add(Nat.mul(1n+j, r), a) == e : Nat}, +hi: Sp.Le(e, A.Flat.end(f)), +steps: Sp.Le(2n+Nat.add(1n+j, r), 1n+q),
  +tc: Nt.Cell, +d: Bool, +ou: Bool, +b: Nat, +ev: {v == Nt.Wd.ptr{tc, d, b, ou} : Nt.Wd}, +lo: Sp.Le(2n, b), +fb: {Nt.Nat.fits(b) == True{} : Bool}, +cs: Aw0.Cells(own9, s, w, b),
  ih: @+t: Nt.State -> As.Moves(s, t) -> {A.Flat.end(Nt.State.flat(t)) == A.Flat.end(f) : Nat} -> Me0.Ended(r, t, Nt.State.flat(t), At.Els.all(j, w), Nat.add(r, a), Fill.run(own9, q, v, Nat.add(r, a), e, r, t, fs))) -> Me0.Ended(r, s, f, At.Els.all(1n+j, w), a, Fill.run(own9, 1n+q, v, a, e, r, s, fs)):
  +end = A.Flat.end(f)
  +se = {L.le.eq(Nat.add(Nat.mul(1n+j, r), a), e, sum) : Sp.Le(Nat.add(Nat.mul(1n+j, r), a), e)}
  +in = {L.lin([Nat.mul(j, r), r, a, e, end], L.P{L.V{1n}, L.V{2n}}, L.V{4n}, [L.F{L.P{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}, L.V{3n}}, L.F{L.V{3n}, L.V{4n}}], (se, (hi, Unit{})), {==}) : Sp.Le(Nat.add(r, a), end)}
  +ne = M.ne.lt(a, e, L.lin([Nat.mul(j, r), r, a, e], L.P{L.C{1n}, L.V{2n}}, L.V{3n}, [L.F{L.P{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}, L.V{3n}}, L.F{L.C{1n}, L.V{1n}}], (se, (one, Unit{})), {==}))
  fill.next(own9, j, q, v, w, a, e, r, s, f, fs, len,
    ptr.step(own9, q, v, w, a, e, r, s, f, fs, found, hf, c, len, one, ne, in, Ft.below(Nat.add(r, a), end, c, in), L.lin([r, q, j], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.P{L.V{2n}, L.V{0n}}}, L.V{1n}}], (steps, Unit{}), {==}), tc, d, ou, b, ev, lo, fb, cs), ih)

def fill.run(+own9: Ow.Own, k: Nat, m: Nat, +v: Nt.Wd, +w: A.Row(), +a: Nat, +e: Nat, +r: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Fill.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +len: {Nv.Wds.length(w) == r : Nat}, +one: Sp.Le(1n, r), +sum: {Nat.add(Nat.mul(m, r), a) == e : Nat}, +hi: Sp.Le(e, A.Flat.end(f)), +steps: Sp.Le(2n+Nat.add(m, r), k), +val: Aw0.Val(own9, s, v, w)) -> Me0.Ended(r, s, f, At.Els.all(m, w), a, Fill.run(own9, k, v, a, e, r, s, fs)):
  match k m:
    case 0n +m0:
      K.ff(Me0.Ended(r, s, f, At.Els.all(m0, w), a, Fill.run(own9, 0n, v, a, e, r, s, fs)), steps)
    case 1n+(+q) 0n:
      %sum : Me0.Ended(r, s, f, Nil{}, a, Fill.run(own9, 1n+q, v, a, _, r, s, fs))
      (s, (fill.end(own9, s, q, v, a, r, fs, L.fst({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}, Aw.Set.found(fs), found)), Me0.filled.none(r, s, f, a, hf)))
    case 1n+(+q) 1n+(+j):
      match j r val:
        case +j0 0n +v0:
          K.ff(Me0.Ended(0n, s, f, At.Els.all(1n+j0, w), a, Fill.run(own9, 1n+q, v, a, e, 0n, s, fs)), one)
        case +j 1n Inr{Tuple{+tc, Tuple{+d, Tuple{+b, Tuple{+ou, Tuple{+ev, Tuple{Tuple{+lo, +fb}, +cs}}}}}}}:
          fill.ptr(own9, j, q, v, w, a, e, 1n, s, f, fs, found, hf, c, len, one, sum, hi, steps, tc, d, ou, b, ev, lo, fb, cs,
            +t => mv => +ee => fill.run(own9, q, j, v, w, Nat.add(1n, a), e, 1n, t, Nt.State.flat(t), fs, found, {==}, (%Equal.sym(Nat, A.Flat.end(Nt.State.flat(t)), A.Flat.end(f), ee) : Ft.Cap(Sp.Pages.most(), _); c), len, one, Me0.sum.next(j, 1n, a, e, sum), (%Equal.sym(Nat, A.Flat.end(Nt.State.flat(t)), A.Flat.end(f), ee) : Sp.Le(e, _); hi), steps, Aw0.val.moves(own9, s, t, v, w, mv, Inr{(tc, (d, (b, (ou, (ev, ((lo, fb), cs))))))})))
        case +j 2n+(+p) Inr{Tuple{+tc, Tuple{+d, Tuple{+b, Tuple{+ou, Tuple{+ev, Tuple{Tuple{+lo, +fb}, +cs}}}}}}}:
          fill.ptr(own9, j, q, v, w, a, e, 2n+p, s, f, fs, found, hf, c, len, one, sum, hi, steps, tc, d, ou, b, ev, lo, fb, cs,
            +t => mv => +ee => fill.run(own9, q, j, v, w, Nat.add(2n+p, a), e, 2n+p, t, Nt.State.flat(t), fs, found, {==}, (%Equal.sym(Nat, A.Flat.end(Nt.State.flat(t)), A.Flat.end(f), ee) : Ft.Cap(Sp.Pages.most(), _); c), len, one, Me0.sum.next(j, 2n+p, a, e, sum), (%Equal.sym(Nat, A.Flat.end(Nt.State.flat(t)), A.Flat.end(f), ee) : Sp.Le(e, _); hi), steps, Aw0.val.moves(own9, s, t, v, w, mv, Inr{(tc, (d, (b, (ou, (ev, ((lo, fb), cs))))))})))
        case 0n 1n Inl{Tuple{+np, +ew}}:
          +le = {L.le.eq(Nat.add(Nat.mul(1n, 1n), a), e, sum) : Sp.Le(1n+a, e)}
          +ge = {L.le.eq(e, Nat.add(Nat.mul(1n, 1n), a), Equal.sym(Nat, Nat.add(Nat.mul(1n, 1n), a), e, sum)) : Sp.Le(e, 1n+a)}
          +lo1 = {L.le.trim(1n, 1n, a, e, {==}, le) : Sp.Le(1n+a, e)}
          +lt = {L.lin([a, e], L.P{L.C{1n}, L.V{1n}}, L.P{L.C{4n}, L.V{0n}}, [L.F{L.V{1n}, L.P{L.C{1n}, L.V{0n}}}], (ge, Unit{}), {==}) : Sp.Le(1n+e, 4n+a)}
          fill.next(own9, 0n, q, v, w, a, e, 1n, s, f, fs, len, scalar.one(own9, s, q, v, w, a, e, f, fs, L.fst({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}, Aw.Set.found(fs), found), hf, c, ew, np, M.ne.lt(a, e, lo1), lo1, lt, hi),
            +t => mv => +ee => fill.run(own9, q, 0n, v, w, Nat.add(1n, a), e, 1n, t, Nt.State.flat(t), fs, found, {==}, (%Equal.sym(Nat, A.Flat.end(Nt.State.flat(t)), A.Flat.end(f), ee) : Ft.Cap(Sp.Pages.most(), _); c), len, one, Me0.sum.next(0n, 1n, a, e, sum), (%Equal.sym(Nat, A.Flat.end(Nt.State.flat(t)), A.Flat.end(f), ee) : Sp.Le(e, _); hi), steps, Aw0.val.moves(own9, s, t, v, w, mv, Inl{(np, ew)})))
        case 1n 1n Inl{Tuple{+np, +ew}}:
          +le = {L.le.eq(Nat.add(Nat.mul(2n, 1n), a), e, sum) : Sp.Le(2n+a, e)}
          +ge = {L.le.eq(e, Nat.add(Nat.mul(2n, 1n), a), Equal.sym(Nat, Nat.add(Nat.mul(2n, 1n), a), e, sum)) : Sp.Le(e, 2n+a)}
          +lo1 = {L.le.trim(1n, 2n, a, e, {==}, le) : Sp.Le(1n+a, e)}
          +lt = {L.lin([a, e], L.P{L.C{1n}, L.V{1n}}, L.P{L.C{4n}, L.V{0n}}, [L.F{L.V{1n}, L.P{L.C{2n}, L.V{0n}}}], (ge, Unit{}), {==}) : Sp.Le(1n+e, 4n+a)}
          fill.next(own9, 1n, q, v, w, a, e, 1n, s, f, fs, len, scalar.one(own9, s, q, v, w, a, e, f, fs, L.fst({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}, Aw.Set.found(fs), found), hf, c, ew, np, M.ne.lt(a, e, lo1), lo1, lt, hi),
            +t => mv => +ee => fill.run(own9, q, 1n, v, w, Nat.add(1n, a), e, 1n, t, Nt.State.flat(t), fs, found, {==}, (%Equal.sym(Nat, A.Flat.end(Nt.State.flat(t)), A.Flat.end(f), ee) : Ft.Cap(Sp.Pages.most(), _); c), len, one, Me0.sum.next(1n, 1n, a, e, sum), (%Equal.sym(Nat, A.Flat.end(Nt.State.flat(t)), A.Flat.end(f), ee) : Sp.Le(e, _); hi), steps, Aw0.val.moves(own9, s, t, v, w, mv, Inl{(np, ew)})))
        case 2n 1n Inl{Tuple{+np, +ew}}:
          +le = {L.le.eq(Nat.add(Nat.mul(3n, 1n), a), e, sum) : Sp.Le(3n+a, e)}
          +ge = {L.le.eq(e, Nat.add(Nat.mul(3n, 1n), a), Equal.sym(Nat, Nat.add(Nat.mul(3n, 1n), a), e, sum)) : Sp.Le(e, 3n+a)}
          +lo1 = {L.le.trim(1n, 3n, a, e, {==}, le) : Sp.Le(1n+a, e)}
          +lt = {L.lin([a, e], L.P{L.C{1n}, L.V{1n}}, L.P{L.C{4n}, L.V{0n}}, [L.F{L.V{1n}, L.P{L.C{3n}, L.V{0n}}}], (ge, Unit{}), {==}) : Sp.Le(1n+e, 4n+a)}
          fill.next(own9, 2n, q, v, w, a, e, 1n, s, f, fs, len, scalar.one(own9, s, q, v, w, a, e, f, fs, L.fst({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}, Aw.Set.found(fs), found), hf, c, ew, np, M.ne.lt(a, e, lo1), lo1, lt, hi),
            +t => mv => +ee => fill.run(own9, q, 2n, v, w, Nat.add(1n, a), e, 1n, t, Nt.State.flat(t), fs, found, {==}, (%Equal.sym(Nat, A.Flat.end(Nt.State.flat(t)), A.Flat.end(f), ee) : Ft.Cap(Sp.Pages.most(), _); c), len, one, Me0.sum.next(2n, 1n, a, e, sum), (%Equal.sym(Nat, A.Flat.end(Nt.State.flat(t)), A.Flat.end(f), ee) : Sp.Le(e, _); hi), steps, Aw0.val.moves(own9, s, t, v, w, mv, Inl{(np, ew)})))
        case 3n+(+i) 1n Inl{Tuple{+np, +ew}}:
          +x = Nat.mul(i, 1n)
          +le4 = {L.le.skip(4n, x, a, e, L.le.eq(Nat.add(Nat.mul(4n+i, 1n), a), e, sum)) : Sp.Le(4n+a, e)}
          +lo1 = {L.le.trim(1n, 4n, a, e, {==}, le4) : Sp.Le(1n+a, e)}
          +sum4 = {Equal.trans(Nat, Nat.add(x, 4n+a), Nat.add(Nat.mul(4n+i, 1n), a), e, L.ring([x, a], L.P{L.V{0n}, L.P{L.C{4n}, L.V{1n}}}, L.P{L.P{L.C{4n}, L.V{0n}}, L.V{1n}}, {==}, {==}), sum) : {Nat.add(Nat.mul(i, 1n), 4n+a) == e : Nat}}
          +steps4 = {L.lin([i, q], L.P{L.C{2n}, L.P{L.V{0n}, L.C{1n}}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.P{L.P{L.C{4n}, L.V{0n}}, L.C{1n}}}, L.P{L.C{1n}, L.V{1n}}}], (steps, Unit{}), {==}) : Sp.Le(2n+Nat.add(i, 1n), q)}
          fill.four(own9, i, q, v, w, a, e, s, f, fs, L.fst({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}, Aw.Set.found(fs), found), hf, c, len, ew, np, M.ne.lt(a, e, lo1), le4, hi,
            +t => mv => +ee => fill.run(own9, q, i, v, w, 4n+a, e, 1n, t, Nt.State.flat(t), fs, found, {==}, (%Equal.sym(Nat, A.Flat.end(Nt.State.flat(t)), A.Flat.end(f), ee) : Ft.Cap(Sp.Pages.most(), _); c), len, one, sum4, (%Equal.sym(Nat, A.Flat.end(Nt.State.flat(t)), A.Flat.end(f), ee) : Sp.Le(e, _); hi), steps4, Aw0.val.moves(own9, s, t, v, w, mv, Inl{(np, ew)})))
        case +j0 2n+(+p) Inl{Tuple{+np, +ew}}:
          K.ff(Me0.Ended(2n+p, s, f, At.Els.all(1n+j0, w), a, Fill.run(own9, 1n+q, v, a, e, 2n+p, s, fs)),
            Equal.sym(Bool, True{}, False{}, Equal.cong(Nat, Bool, x => Nat.is_eq(x, 1n), 1n, 2n+p, (%ew : {Nv.Wds.length(_) == 2n+p : Nat}; len))))

def All.run(+own9: Ow.Own, +k: Nat, +w: Nt.Wd, +i: Nat, +n: Nat, +a: Nat, +t: A.Sh, +b: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.array.all()}, [w, Nt.Wd.num{i}, Nt.Wd.num{n}, Nt.Wd.adr{a}, A.Sh.wd(t, b)], s, fs)

def all.end(+own9: Ow.Own, s: Nt.State, +q: Nat, +w: Nt.Wd, +n: Nat, +a: Nat, +t: A.Sh, +b: Nat, +fs: List<&2, Nt.Fun>, +found: Me0.All.code(fs)) -> {All.run(own9, 1n+q, w, n, n, a, t, b, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      D0.fun.run(own9, Rt.Fun.array.all(), q, [w, Nt.Wd.num{n}, Nt.Wd.num{n}, Nt.Wd.adr{a}, A.Sh.wd(t, b)], Nt.State{m, gs, pages, max, oks}, fs, Nt.Res.ret{Nt.Wd.num{0n}, Nt.State{m, gs, pages, max, oks}}, found, {==},
        Inl{(O.some(Bool, Nat.is_eq(n, n), True{}, K.eq.refl(n)), (Nt.Wd.num{0n}, ({==}, {==})))}, {==})

def all.goes(+own9: Ow.Own, s: Nt.State, t1: Nt.State, +q: Nat, +y: Nat, +s0: Nat, +k0: Nat, +ou: Bool, +i: Nat, +n: Nat, +a: Nat, +t: A.Sh, +b: Nat, +z: Nat, +fs: List<&2, Nt.Fun>, +u: Nt.Res, +found: Me0.All.code(fs),
  +fa: {Nt.Nat.fits(Nat.add(A.Sh.r(t), a)) == True{} : Bool}, +fr: {Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool}, +fy: {Nt.Nat.fits(y) == True{} : Bool}, +f0: {Nt.Nat.fits(s0) == True{} : Bool}, +fi: {Nt.Nat.fits(1n+i) == True{} : Bool}, +fs0: {Nt.Nat.fits(Nat.add(i, s0)) == True{} : Bool}, +ne: {Nat.is_eq(i, n) == False{} : Bool},
  +find: {Ag0.Find.run(own9, q, y, t, b, Nat.add(i, s0), s, fs) == Nt.Res.ret{Nt.Wd.adr{z}, s} : Nt.Res}, +put: {Aw0.Move.run(own9, q, z, a, 0n, A.Sh.r(t), s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, t1} : Nt.Res},
  h: {All.run(own9, q, Nt.Wd.arr{y, s0, k0, ou}, 1n+i, n, Nat.add(A.Sh.r(t), a), t, b, t1, fs) == u : Nt.Res}) -> {All.run(own9, 1n+q, Nt.Wd.arr{y, s0, k0, ou}, i, n, a, t, b, s, fs) == u : Nt.Res}:
  match s t1:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nt.State{+m1, +gs1, +pages1, +max1, +oks1}:
      +s1 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +w = {Nt.Wd.arr{y, s0, k0, ou} : Nt.Wd}
      +tw = A.Sh.wd(t, b)
      +r = A.Sh.r(t)
      +ey = Nt.Op.run(Nt.Op.adr{}, w, Nt.Wd.none{})
      +ej = Nt.Exp.op.run(Nt.Op.add{}, Nt.Op.run(Nt.Op.from{}, w, Nt.Wd.none{}), Some{Nt.Wd.num{i}})
      +er = Nt.Op.run(Nt.Op.size{}, Nt.Wd.none{}, tw)
      +i1 = Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{i}, Nt.Wd.num{1n})
      +an = Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{a}}, er)
      +a2 = {Nat.add(r, a) : Nat}
      D0.fun.run(own9, Rt.Fun.array.all(), q, [w, Nt.Wd.num{i}, Nt.Wd.num{n}, Nt.Wd.adr{a}, tw], s1, fs, u, found, {==},
        Inr{(O.some(Bool, Nat.is_eq(i, n), False{}, ne),
          ([Nt.Wd.adr{y}, tw, Nt.Wd.num{Nat.add(i, s0)}], (Nt.Wd.adr{z}, (s1, (Ao.cons(ey, Nt.Wd.adr{y}, Nt.Wds.cons(Some{tw}, Nt.Wds.cons(ej, Some{Nil{}})), [tw, Nt.Wd.num{Nat.add(i, s0)}], O.fit.yes(Nt.Wd.adr{y}, Nt.Nat.fits(y), fy),
              Ao.cons(Some{tw}, tw, Nt.Wds.cons(ej, Some{Nil{}}), [Nt.Wd.num{Nat.add(i, s0)}], {==}, Ao.cons(ej, Nt.Wd.num{Nat.add(i, s0)}, Some{Nil{}}, Nil{},
                Ao.op.at(Nt.Op.add{}, Nt.Op.run(Nt.Op.from{}, w, Nt.Wd.none{}), Some{Nt.Wd.num{i}}, Nt.Wd.num{s0}, Nt.Wd.num{i}, Some{Nt.Wd.num{Nat.add(i, s0)}}, O.fit.yes(Nt.Wd.num{s0}, Nt.Nat.fits(s0), f0), {==}, Ao.add(s0, i, Nat.add(i, s0), {==}, fs0)), {==}))), (find,
          ([Nt.Wd.adr{z}, Nt.Wd.adr{a}, Nt.Wd.num{0n}, Nt.Wd.num{r}], (Nt.Wd.num{0n}, (Nt.State{m1, gs1, pages1, max1, oks1}, (Ao.cons(Some{Nt.Wd.adr{z}}, Nt.Wd.adr{z}, Nt.Wds.cons(Some{Nt.Wd.adr{a}}, Nt.Wds.cons(Some{Nt.Wd.num{0n}}, Nt.Wds.cons(er, Some{Nil{}}))), [Nt.Wd.adr{a}, Nt.Wd.num{0n}, Nt.Wd.num{r}], {==},
              Ao.cons(Some{Nt.Wd.adr{a}}, Nt.Wd.adr{a}, Nt.Wds.cons(Some{Nt.Wd.num{0n}}, Nt.Wds.cons(er, Some{Nil{}})), [Nt.Wd.num{0n}, Nt.Wd.num{r}], {==},
                Ao.cons(Some{Nt.Wd.num{0n}}, Nt.Wd.num{0n}, Nt.Wds.cons(er, Some{Nil{}}), [Nt.Wd.num{r}], {==}, Ao.cons(er, Nt.Wd.num{r}, Some{Nil{}}, Nil{}, Ag.sh.size(t, b, fr), {==})))), (put,
            ([w, Nt.Wd.num{1n+i}, Nt.Wd.num{n}, Nt.Wd.adr{a2}, tw], (Ao.cons(Some{w}, w, Nt.Wds.cons(i1, Nt.Wds.cons(Some{Nt.Wd.num{n}}, Nt.Wds.cons(an, Some{[tw]}))), [Nt.Wd.num{1n+i}, Nt.Wd.num{n}, Nt.Wd.adr{a2}, tw], {==},
                Ao.cons(i1, Nt.Wd.num{1n+i}, Nt.Wds.cons(Some{Nt.Wd.num{n}}, Nt.Wds.cons(an, Some{[tw]})), [Nt.Wd.num{n}, Nt.Wd.adr{a2}, tw], Ao.add(i, 1n, 1n+i, {==}, fi),
                  Ao.cons(Some{Nt.Wd.num{n}}, Nt.Wd.num{n}, Nt.Wds.cons(an, Some{[tw]}), [Nt.Wd.adr{a2}, tw], {==},
                    Ao.cons(an, Nt.Wd.adr{a2}, Some{[tw]}, [tw], Me0.step.exp(a, t, b, fr, fa), {==})))), h)))))))))))))}, {==})

def all.next(+own9: Ow.Own, +j: Nat, +q: Nat, +y: Nat, +s0: Nat, +k0: Nat, +ou: Bool, +i: Nat, +n: Nat, +a: Nat, +t: A.Sh, +b: Nat, +z: Nat, +v: A.Row(), +ea: List<&2, A.Row()>, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.All.code(fs),
  +fa: {Nt.Nat.fits(Nat.add(A.Sh.r(t), a)) == True{} : Bool}, +fr: {Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool}, +fy: {Nt.Nat.fits(y) == True{} : Bool}, +f0: {Nt.Nat.fits(s0) == True{} : Bool}, +fi: {Nt.Nat.fits(1n+i) == True{} : Bool}, +fs0: {Nt.Nat.fits(Nat.add(i, s0)) == True{} : Bool}, +ne: {Nat.is_eq(i, n) == False{} : Bool},
  +get: {A.Els.get(ea, Nat.add(i, s0)) == Some{v} : Maybe<&2, A.Row()>}, +find: {Ag0.Find.run(own9, q, y, t, b, Nat.add(i, s0), s, fs) == Nt.Res.ret{Nt.Wd.adr{z}, s} : Nt.Res}, +len: {Nv.Wds.length(v) == A.Sh.r(t) : Nat},
  +one: Aw.Did(s, f, Au.Row.puts(v, a), Aw0.Move.run(own9, q, z, a, 0n, A.Sh.r(t), s, fs)),
  ih: @+t1: Nt.State -> Aw.Has(f, Au.Row.puts(v, a), Nt.State.flat(t1)) -> Me0.Ended(A.Sh.r(t), t1, Nt.State.flat(t1), At.Els.cut(j, 1n+Nat.add(i, s0), ea), Nat.add(A.Sh.r(t), a), All.run(own9, q, Nt.Wd.arr{y, s0, k0, ou}, 1n+i, n, Nat.add(A.Sh.r(t), a), t, b, t1, fs))) ->
  Me0.Ended(A.Sh.r(t), s, f, At.Els.cut(1n+j, Nat.add(i, s0), ea), a, All.run(own9, 1n+q, Nt.Wd.arr{y, s0, k0, ou}, i, n, a, t, b, s, fs)):
  (+t1, (+eq, (+m1, +h1))) = one
  +r = A.Sh.r(t)
  +w = {Nt.Wd.arr{y, s0, k0, ou} : Nt.Wd}
  %Equal.sym(A.Row(), A.Row.or(A.Els.get(ea, Nat.add(i, s0))), v, Equal.cong(Maybe<&2, A.Row()>, A.Row(), z => A.Row.or(z), A.Els.get(ea, Nat.add(i, s0)), Some{v}, get)) :
    Me0.Ended(r, s, f, Con{_, At.Els.cut(j, 1n+Nat.add(i, s0), ea)}, a, All.run(own9, 1n+q, w, i, n, a, t, b, s, fs))
  Me0.ended.step(r, s, t1, f, v, At.Els.cut(j, 1n+Nat.add(i, s0), ea), a, All.run(own9, q, w, 1n+i, n, Nat.add(r, a), t, b, t1, fs), All.run(own9, 1n+q, w, i, n, a, t, b, s, fs), len, m1, h1, ih(t1, h1),
    +o => h => all.goes(own9, s, t1, q, y, s0, k0, ou, i, n, a, t, b, z, fs, o, found, fa, fr, fy, f0, fi, fs0, ne, find, eq, h))

def all.found(+own9: Ow.Own, +q: Nat, +j: Nat, +top: Nat, +y: Nat, +s0: Nat, +k0: Nat, +ou: Bool, +i: Nat, +n: Nat, +a: Nat, +ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, +ea: List<&2, A.Row()>, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.All.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +mem: Al.Memory(ds, f),
  +fine: A.Els.fine(A.Sh.r(t), ea), +in: Sp.Le(Nat.add(A.Sh.r(t), a), A.Flat.end(f)), +it: Sp.Le(Nat.add(A.Sh.r(t), a), top), +free: Me0.Free(ds, a, top), +fy: {Nt.Nat.fits(y) == True{} : Bool}, +f0: {Nt.Nat.fits(s0) == True{} : Bool}, +fi: {Nt.Nat.fits(1n+i) == True{} : Bool}, +fs0: {Nt.Nat.fits(Nat.add(i, s0)) == True{} : Bool}, +ne: {Nat.is_eq(i, n) == False{} : Bool},
  +steps: Sp.Le(1n+A.Sh.r(t), q), h: Al.Found(ds, A.Sh.r(t), ea, Nat.add(i, s0), s, Ag0.Find.run(own9, q, y, t, b, Nat.add(i, s0), s, fs)),
  ih: @+v: A.Row() -> {Nv.Wds.length(v) == A.Sh.r(t) : Nat} -> @+t1: Nt.State -> Aw.Has(f, Au.Row.puts(v, a), Nt.State.flat(t1)) -> Me0.Ended(A.Sh.r(t), t1, Nt.State.flat(t1), At.Els.cut(j, 1n+Nat.add(i, s0), ea), Nat.add(A.Sh.r(t), a), All.run(own9, q, Nt.Wd.arr{y, s0, k0, ou}, 1n+i, n, Nat.add(A.Sh.r(t), a), t, b, t1, fs))) ->
  Me0.Ended(A.Sh.r(t), s, f, At.Els.cut(1n+j, Nat.add(i, s0), ea), a, All.run(own9, 1n+q, Nt.Wd.arr{y, s0, k0, ou}, i, n, a, t, b, s, fs)):
  (fa, (_, fm)) = found
  (+v, (+get, (+z, (at, +find)))) = h
  (row, held0) = at
  +r = A.Sh.r(t)
  +c = {Ag.memory.cap(ds, f, mem) : Ft.Cap(Sp.Pages.most(), A.Flat.end(f))}
  +held = {held0 : Al.Held(ds, z, r)}
  +len = {L.fst({Nv.Wds.length(v) == r : Nat}, A.Row.fine(v), Ae.fine.get(r, ea, Nat.add(i, s0), v, fine, get)) : {Nv.Wds.length(v) == r : Nat}}
  all.next(own9, j, q, y, s0, k0, ou, i, n, a, t, b, z, v, ea, s, f, fs, fa, Ft.below(Nat.add(r, a), A.Flat.end(f), c, in), Ft.below(r, A.Flat.end(f), c, K.le.trans(r, Nat.add(r, a), A.Flat.end(f), K.le.add(r, a), in)), fy, f0, fi, fs0, ne, get, find, len,
    Aw0.move.run(own9, q, v, z, a, 0n, r, s, f, fs, fm, hf, c, Equal.trans(Nat, Nat.add(Nv.Wds.length(v), 0n), Nv.Wds.length(v), r, K.add.zero(Nv.Wds.length(v)), len), Me0.held.off(ds, z, r, a, Nat.add(r, a), held, Me0.free.up(ds, a, a, top, Nat.add(r, a), K.le.refl(a), it, free)),
      Al.held.in(ds, f, z, r, Nat.add(r, z), mem, held, K.le.refl(Nat.add(r, z))), in, (%hf : A.Row.in(v, Nt.Flat.ws(_), z); row), (%Equal.sym(Nat, Nv.Wds.length(v), r, len) : Sp.Le(1n+_, q); steps)), ih(v, len))

def all.run(+own9: Ow.Own, k: Nat, m: Nat, +top: Nat, +y: Nat, +s0: Nat, +k0: Nat, +ou: Bool, +i: Nat, +n: Nat, +a: Nat, +t: A.Sh, +b: Nat, +x: A.Blk, +ds: List<&2, A.Blk>, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.All.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd},
  +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +flat: A.Flat.is(f, ds, max), +from: Me0.Source(ds, t, b, x, y, ea), +free: Me0.Free(ds, a, top), +sum: {Nat.add(m, i) == n : Nat}, +fit: Sp.Le(Nat.add(Nat.mul(m, A.Sh.r(t)), a), top), +te: Sp.Le(top, A.Flat.end(f)),
  +le: Sp.Le(Nat.add(n, s0), A.Els.len(ea)), +steps: Sp.Le(2n+Nat.add(m, A.Flat.end(f)), k)) -> Me0.Ended(A.Sh.r(t), s, f, At.Els.cut(m, Nat.add(i, s0), ea), a, All.run(own9, k, Nt.Wd.arr{y, s0, k0, ou}, i, n, a, t, b, s, fs)):
  match k m from:
    case 0n +m0 _:
      K.ff(Me0.Ended(A.Sh.r(t), s, f, At.Els.cut(m0, Nat.add(i, s0), ea), a, All.run(own9, 0n, Nt.Wd.arr{y, s0, k0, ou}, i, n, a, t, b, s, fs)), steps)
    case 1n+(+q) 0n _:
      %sum : Me0.Ended(A.Sh.r(t), s, f, Nil{}, a, All.run(own9, 1n+q, Nt.Wd.arr{y, s0, k0, ou}, i, _, a, t, b, s, fs))
      (s, (all.end(own9, s, q, Nt.Wd.arr{y, s0, k0, ou}, i, a, t, b, fs, L.fst(Me0.All.code(fs), Sp.And(Ag.Find.found(fs), Aw.Move.found(fs)), found)), Me0.filled.none(A.Sh.r(t), s, f, a, hf)))
    case 1n+(+q) 1n+(+j) Tuple{+has, Tuple{+sh, +at}}:
      +end = A.Flat.end(f)
      +r = A.Sh.r(t)
      +a2 = {Nat.add(r, a) : Nat}
      +ei = A.Els.len(ea)
      +se = {L.le.eq(Nat.add(1n+j, i), n, sum) : Sp.Le(Nat.add(1n+j, i), n)}
      +lt = {L.le.skip(1n, j, i, n, se) : Sp.Le(1n+i, n)}
      +it = {L.lin([a, top, Nat.mul(j, r), r], L.P{L.V{3n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.P{L.V{3n}, L.V{2n}}, L.V{0n}}, L.V{1n}}], (fit, Unit{}), {==}) : Sp.Le(a2, top)}
      +in = {K.le.trans(a2, top, end, it, te) : Sp.Le(a2, end)}
      +ws = Nt.Flat.ws(f)
      +iss = {Ag.dir.is(ds, f, max, b, x, flat, has) : Al.Block.is(x, b, ws, end)}
      +rd = {Ag.flat.reads(ds, f, max, c, flat) : Ag.Reads(ds, f)}
      +mem = {Ag.reads.memory(ds, f, rd) : Al.Memory(ds, f)}
      +inn = {Al.memory.in(ds, f, mem) : A.Dir.in(ds, ws)}
      +small = {Ac.blk.small(x, b, ws, y, ea, end, iss, at) : Sp.Le(ei, end)}
      all.found(own9, q, j, top, y, s0, k0, ou, i, n, a, ds, t, b, ea, s, f, fs, found, hf, mem, L.snd(A.Sh.fine(t), A.Els.fine(r, ea), Ac.blk.fine(x, t, b, ws, y, ea, end, iss, sh, at)), in, it, free,
        Ag.top.fits(ds, f, y, A.Sh.wd(t, b), mem, Ag.blk.word(x, ds, ws, inn, y, t, b, ea, Ag.reads.linked(ds, f, b, x, rd, has), has, Al.dir.block(ds, ws, b, x, inn, has), sh, at)),
        Ft.below(s0, end, c, L.lin([s0, n, ei, end], L.V{0n}, L.V{3n}, [L.F{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}, L.F{L.V{2n}, L.V{3n}}], (le, (small, Unit{})), {==})),
        Ft.below(1n+i, end, c, L.lin([i, n, s0, ei, end], L.P{L.C{1n}, L.V{0n}}, L.V{4n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}, L.F{L.V{3n}, L.V{4n}}], (lt, (le, (small, Unit{}))), {==})),
        Ft.below(Nat.add(i, s0), end, c, L.lin([i, n, s0, ei, end], L.P{L.V{0n}, L.V{2n}}, L.V{4n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}, L.F{L.V{3n}, L.V{4n}}], (lt, (le, (small, Unit{}))), {==})), M.ne.lt(i, n, lt),
        L.lin([r, a, end, j, q], L.P{L.C{1n}, L.V{0n}}, L.V{4n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.C{2n}, L.P{L.V{3n}, L.V{2n}}}, L.V{4n}}], (in, (steps, Unit{})), {==}),
        Ag0.find.run(own9, q, ds, y, t, Nat.add(i, s0), b, x, ea, s, fs, Me0.all.find(fs, found), (%Equal.sym(Nt.Wd, Nt.State.flat(s), f, hf) : Ag.Reads(ds, _); rd), (%Equal.sym(Nt.Wd, Nt.State.flat(s), f, hf) : Sp.Le(1n+A.Flat.end(_), q); L.lin([end, j, q], L.P{L.C{1n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.C{2n}, L.P{L.V{1n}, L.V{0n}}}, L.V{2n}}], (steps, Unit{}), {==})), has, sh, at, L.lin([i, n, s0, ei], L.P{L.C{1n}, L.P{L.V{0n}, L.V{2n}}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}], (lt, (le, Unit{})), {==})),
        +v => +len => +t1 => +h1 =>
          +ee = {Equal.sym(Nat, A.Flat.end(Nt.State.flat(t1)), end, Aw.has.end(f, Nt.State.flat(t1), Au.Row.puts(v, a), h1)) : {end == A.Flat.end(Nt.State.flat(t1)) : Nat}}
          all.run(own9, q, j, top, y, s0, k0, ou, 1n+i, n, a2, t, b, x, ds, ea, max, t1, Nt.State.flat(t1), fs, found, {==}, (%ee : Ft.Cap(Sp.Pages.most(), _); c), Me0.is.puts(f, ds, max, Au.Row.puts(v, a), Nt.State.flat(t1), a, a2, h1, Au.row.inside(r, v, a, a, a2, len, K.le.refl(a), K.le.refl(a2)), Me0.free.up(ds, a, a, top, a2, K.le.refl(a), it, free), flat), (has, (sh, at)),
            Me0.free.up(ds, a, a2, top, top, L.le.up(r, a), K.le.refl(top), free), Equal.trans(Nat, Nat.add(j, 1n+i), Nat.add(1n+j, i), n, K.add.succ(j, i), sum),
            L.lin([Nat.mul(j, r), r, a, top], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.V{3n}, [L.F{L.P{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}, L.V{3n}}], (fit, Unit{}), {==}), (%ee : Sp.Le(top, _); te), le, (%ee : Sp.Le(2n+Nat.add(j, _), q); steps)))
