# arr_fill.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/arr_fill.bend as Me0
import ./plain_gc_does.bend as D0
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ./plain_arr_get.bend as Ag0
import ./plain_arr_row.bend as Aw0
import ../../../../../Compiler/Runtime/proofs/arr_get.bend as Ag
import ../../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../../Compiler/Runtime/proofs/arr_tree.bend as At
import ../../../../../Compiler/Runtime/proofs/arr_push.bend as Au
import ../../../../../Compiler/Runtime/proofs/arr_row.bend as Aw
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Runtime/proofs/arr_els.bend as Ae
import ../../../../../Compiler/Runtime/proofs/arr_look.bend as Al
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/arr_cell.bend as Ac
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M

def All.run(+own9: Gv9.Low, +k: Nat, +w: Nt.Wd, +i: Nat, +n: Nat, +a: Nat, +t: A.Sh, +b: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.array.all()}, [w, Nt.Wd.num{i}, Nt.Wd.num{n}, Nt.Wd.adr{a}, A.Sh.wd(t, b)], s, fs)

def all.end(+own9: Gv9.Low, s: Nt.State, +q: Nat, +w: Nt.Wd, +n: Nat, +a: Nat, +t: A.Sh, +b: Nat, +fs: List<&2, Nt.Fun>, +found: Me0.All.code(fs)) -> {All.run(own9, 1n+q, w, n, n, a, t, b, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      D0.fun.run(own9, Rt.Fun.array.all(), q, [w, Nt.Wd.num{n}, Nt.Wd.num{n}, Nt.Wd.adr{a}, A.Sh.wd(t, b)], Nt.State{m, gs, pages, max, oks}, fs, Nt.Res.ret{Nt.Wd.num{0n}, Nt.State{m, gs, pages, max, oks}}, found, {==},
        Inl{(O.some(Bool, Nat.is_eq(n, n), True{}, K.eq.refl(n)), (Nt.Wd.num{0n}, ({==}, {==})))}, {==})

def all.goes(+own9: Gv9.Low, s: Nt.State, t1: Nt.State, +q: Nat, +y: Nat, +s0: Nat, +k0: Nat, +ou: Bool, +i: Nat, +n: Nat, +a: Nat, +t: A.Sh, +b: Nat, +z: Nat, +fs: List<&2, Nt.Fun>, +u: Nt.Res, +found: Me0.All.code(fs),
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

def all.next(+own9: Gv9.Low, +j: Nat, +q: Nat, +y: Nat, +s0: Nat, +k0: Nat, +ou: Bool, +i: Nat, +n: Nat, +a: Nat, +t: A.Sh, +b: Nat, +z: Nat, +v: A.Row(), +ea: List<&2, A.Row()>, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.All.code(fs),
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

def all.found(+own9: Gv9.Low, +q: Nat, +j: Nat, +top: Nat, +y: Nat, +s0: Nat, +k0: Nat, +ou: Bool, +i: Nat, +n: Nat, +a: Nat, +ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, +ea: List<&2, A.Row()>, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.All.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +mem: Al.Memory(ds, f),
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

def all.run(+own9: Gv9.Low, k: Nat, m: Nat, +top: Nat, +y: Nat, +s0: Nat, +k0: Nat, +ou: Bool, +i: Nat, +n: Nat, +a: Nat, +t: A.Sh, +b: Nat, +x: A.Blk, +ds: List<&2, A.Blk>, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.All.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd},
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
