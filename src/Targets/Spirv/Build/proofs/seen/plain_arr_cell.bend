# arr_cell.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Runtime/proofs/arr_cell.bend as Me0
import ./plain_gc_does.bend as D0
import ../../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Shared/proofs/nums.bend as Nu
import ./plain_arr_get.bend as Ag0
import ../../../../../Compiler/Runtime/proofs/arr_els.bend as Ae
import ../../../../../Compiler/Runtime/proofs/arr_get.bend as Ag
import ../../../../../Compiler/Runtime/proofs/arr_look.bend as Al

def Cell.run(+own9: Ow.Own, +k: Nat, +t: Nt.Wd, +e: Nat, +i: Nat, +r: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.array.cell()}, [t, Nt.Wd.adr{e}, Nt.Wd.num{i}, Nt.Wd.num{r}], s, fs)

def cell.end(+own9: Ow.Own, +q: Nat, +u: List<&2, Word(8n)>, +d: Bool, +o: Bool, +b: Nat, +e: Nat, +r: Nat, +h: Nat, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +found: Me0.Cell.found(fs),
  +cm: Ft.Cap(Sp.Pages.most(), Me0.Words(pages)), +in: Sp.Le(1n+h, Me0.Words(pages)), +hi: Sp.Le(Nat.add(r, h), Me0.Words(pages))) ->
  {Cell.run(own9, 1n+q, Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, b, o}, e, r, r, Me0.St(m, h, gs, pages, max, oks), fs) == Nt.Res.ret{Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, h, True{}}, Me0.St(m, Nat.add(r, h), gs, pages, max, oks)} : Nt.Res}:
  D0.fun.run(own9, Rt.Fun.array.cell(), q, [Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, b, o}, Nt.Wd.adr{e}, Nt.Wd.num{r}, Nt.Wd.num{r}], Me0.St(m, h, gs, pages, max, oks), fs, Nt.Res.ret{Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, h, True{}}, Me0.St(m, Nat.add(r, h), gs, pages, max, oks)}, found, {==},
    Inl{(O.some(Bool, Nat.is_eq(r, r), True{}, K.eq.refl(r)), (Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, h, True{}}, (Ao.op.at(Nt.Op.fresh{}, Nt.Exp.op.run(Nt.Op.move{}, Some{Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, b, o}}, Some{Nt.Wd.adr{h}}), Some{Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, b, o}}, Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, h, o}, Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, b, o}, Some{Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, h, True{}}}, O.fit.yes(Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, h, o}, Nt.Nat.fits8(h), Ft.eight(h, Me0.Words(pages), cm, in)), {==}, O.fit.yes(Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, h, True{}}, Nt.Nat.fits8(h), Ft.eight(h, Me0.Words(pages), cm, in))),
      (Nt.Wd.adr{Nat.add(r, h)}, (Ao.plus(h, r, Nat.add(r, h), {==}, Ft.below(Nat.add(r, h), Me0.Words(pages), cm, hi)), (Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, h, True{}}, ({==}, {==})))))))}, {==})

def cell.goes(+own9: Ow.Own, +q: Nat, +t: Nt.Wd, +e: Nat, +i: Nat, +r: Nat, +v: Nt.Wd, +h: Nat, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +u: Nt.Res, +found: Me0.Cell.found(fs),
  +hf: {Nt.Mem.get(m, Nt.Flat.at()) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +cm: Ft.Cap(Sp.Pages.most(), Me0.Words(pages)), +a: Ao.In(f, Nat.add(i, e)), +j: Sp.Le(1n+i, A.Flat.end(f)), +lo: Sp.Le(2n, h), +b: Sp.Le(1n+Nat.add(i, h), Me0.Words(pages)),
  +ne: {Nat.is_eq(i, r) == False{} : Bool}, +has: A.Is(Nt.Flat.ws(f), Nat.add(i, e), v), k: {Cell.run(own9, q, t, e, 1n+i, r, Me0.St(Nt.Wds.set(m, Nat.add(i, h), v), h, gs, pages, max, oks), fs) == u : Nt.Res}, +ok: {Gv9.Put.ok(own9, Nat.add(i, h)) == True{} : Bool}) -> {Cell.run(own9, 1n+q, t, e, i, r, Me0.St(m, h, gs, pages, max, oks), fs) == u : Nt.Res}:
  +s = {Me0.St(m, h, gs, pages, max, oks) : Nt.State}
  +end = A.Flat.end(f)
  +y = Nat.add(i, h)
  +ae = {Ao.plus(e, i, Nat.add(i, e), {==}, Ft.below(Nat.add(i, e), end, c, K.le.trans(Nat.add(i, e), 1n+Nat.add(i, e), end, L.le.up(1n, Nat.add(i, e)), a))) : {Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{e}, Nt.Wd.num{i}) == Some{Nt.Wd.adr{Nat.add(i, e)}} : Maybe<&2, Nt.Wd>}}
  +ah = {Ao.plus(h, i, y, {==}, Ft.below(y, Me0.Words(pages), cm, K.le.trans(y, 1n+y, Me0.Words(pages), L.le.up(1n, y), b))) : {Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{h}, Nt.Wd.num{i}) == Some{Nt.Wd.adr{y}} : Maybe<&2, Nt.Wd>}}
  D0.fun.run(own9, Rt.Fun.array.cell(), q, [t, Nt.Wd.adr{e}, Nt.Wd.num{i}, Nt.Wd.num{r}], s, fs, u, found, {==},
    Inr{(O.some(Bool, Nat.is_eq(i, r), False{}, ne), (v, (Ao.fetch(s, f, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{e}, Nt.Wd.num{i}), Nat.add(i, e), v, hf, ae, a, has),
      (y, (v, (Me0.St(Nt.Wds.set(m, y, v), h, gs, pages, max, oks), (Me0.place.to(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{h}, Nt.Wd.num{i}), y, ah), ({==}, (Gv9.store.of(own9, s, y, v, Some{Me0.St(Nt.Wds.set(m, y, v), h, gs, pages, max, oks)}, ok, Me0.store.to(Nt.Mem.has(y, pages), Nat.is_eq(y, Nt.Flat.at()), y, v, h, m, gs, pages, max, oks, K.le.lt(y, Me0.Words(pages), b), M.ne.gt(y, 1n, L.lin([h, i], L.C{2n}, L.P{L.V{1n}, L.V{0n}}, [L.F{L.C{2n}, L.V{0n}}], (lo, Unit{}), {==})))),
        ([t, Nt.Wd.adr{e}, Nt.Wd.num{1n+i}, Nt.Wd.num{r}], (Ao.cons(Some{t}, t, Nt.Wds.cons(Some{Nt.Wd.adr{e}}, Nt.Wds.cons(Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{i}, Nt.Wd.num{1n}), Some{[Nt.Wd.num{r}]})), [Nt.Wd.adr{e}, Nt.Wd.num{1n+i}, Nt.Wd.num{r}], {==},
            Ao.cons(Some{Nt.Wd.adr{e}}, Nt.Wd.adr{e}, Nt.Wds.cons(Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{i}, Nt.Wd.num{1n}), Some{[Nt.Wd.num{r}]}), [Nt.Wd.num{1n+i}, Nt.Wd.num{r}], {==},
              Ao.cons(Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{i}, Nt.Wd.num{1n}), Nt.Wd.num{1n+i}, Some{[Nt.Wd.num{r}]}, [Nt.Wd.num{r}], Ao.add(i, 1n, 1n+i, {==}, Ft.below(1n+i, end, c, j)), {==}))), k)))))))))))}, {==})

def cell.run(+own9: Ow.Own, k: Nat, w: List<&2, Nt.Wd>, +u: List<&2, Word(8n)>, +d: Bool, +o: Bool, +b: Nat, +e: Nat, +i: Nat, +r: Nat, +h: Nat, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Cell.found(fs),
  +hf: {Nt.Mem.get(m, Nt.Flat.at()) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +cm: Ft.Cap(Sp.Pages.most(), Me0.Words(pages)), +sum: {Nat.add(Nv.Wds.length(w), i) == r : Nat}, +hi: Sp.Le(Nat.add(r, e), A.Flat.end(f)), +lo: Sp.Le(2n, h),
  +some: Sp.Le(1n, r), +room: Sp.Le(Nat.add(r, h), Me0.Words(pages)), +in: A.Row.in(w, Nt.Flat.ws(f), Nat.add(i, e)), +steps: Sp.Le(1n+Nv.Wds.length(w), k), +ok: {Gv9.Puts.ok(own9, h, r) == True{} : Bool}) ->
  {Cell.run(own9, k, Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, b, o}, e, i, r, Me0.St(m, h, gs, pages, max, oks), fs) == Nt.Res.ret{Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, h, True{}}, Me0.St(Nt.Mem.put(w, m, Nat.add(i, h)), Nat.add(r, h), gs, pages, max, oks)} : Nt.Res}:
  match k w in:
    case 0n +w0 _:
      K.ff({Cell.run(own9, 0n, Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, b, o}, e, i, r, Me0.St(m, h, gs, pages, max, oks), fs) == Nt.Res.ret{Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, h, True{}}, Me0.St(Nt.Mem.put(w0, m, Nat.add(i, h)), Nat.add(r, h), gs, pages, max, oks)} : Nt.Res}, steps)
    case 1n+(+q) Nil{} _:
      %Equal.sym(Nat, i, r, sum) : {Cell.run(own9, 1n+q, Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, b, o}, e, _, r, Me0.St(m, h, gs, pages, max, oks), fs) == Nt.Res.ret{Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, h, True{}}, Me0.St(m, Nat.add(r, h), gs, pages, max, oks)} : Nt.Res}
      cell.end(own9, q, u, d, o, b, e, r, h, m, gs, pages, max, oks, fs, found, cm, K.le.trans(1n+h, Nat.add(r, h), Me0.Words(pages), L.lin([r, h], L.P{L.C{1n}, L.V{1n}}, L.P{L.V{0n}, L.V{1n}}, [L.F{L.C{1n}, L.V{0n}}], (some, Unit{}), {==}), room), room)
    case 1n+(+q) Con{+v, +rest} Tuple{+has, +more}:
      +n = Nv.Wds.length(rest)
      +end = A.Flat.end(f)
      +y = Nat.add(i, h)
      +m2 = Nt.Wds.set(m, y, v)
      +le = {L.le.eq(1n+Nat.add(n, i), r, sum) : Sp.Le(1n+Nat.add(n, i), r)}
      +ir = {L.le.skip(1n, n, i, r, le) : Sp.Le(1n+i, r)}
      cell.goes(own9, q, Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, b, o}, e, i, r, v, h, m, gs, pages, max, oks, f, fs, Nt.Res.ret{Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, h, True{}}, Me0.St(Nt.Mem.put(rest, m2, 1n+y), Nat.add(r, h), gs, pages, max, oks)}, found, hf, c, cm,
        L.le.inside(i, r, e, end, ir, hi),
        L.tr(1n+i, r, end, ir, L.tr(r, Nat.add(r, e), end, K.le.add(r, e), hi)), lo,
        L.le.inside(i, r, h, Me0.Words(pages), ir, room), M.ne.lt(i, r, ir), has,
        cell.run(own9, q, rest, u, d, o, b, e, 1n+i, r, h, m2, gs, pages, max, oks, f, fs, found,
          Equal.trans(Nt.Wd, Nt.Mem.get(m2, Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), f, M.get.other(m, y, Nt.Flat.at(), v, M.ne.gt(y, 1n, L.lin([h, i], L.C{2n}, L.P{L.V{1n}, L.V{0n}}, [L.F{L.C{2n}, L.V{0n}}], (lo, Unit{}), {==}))), hf), c, cm,
          Equal.trans(Nat, Nat.add(n, 1n+i), 1n+Nat.add(n, i), r, K.add.succ(n, i), sum), hi, lo, some, room, more, steps, ok), Gv9.puts.at(own9, h, r, i, ir, ok))

def Roomy(+own9: Ow.Own, s: Nt.State) -> Data:
  match s:
    case Nt.State{_, +gs, +pages, _, _}:
      Sp.And(Ft.Cap(Sp.Pages.most(), Me0.Words(pages)), Hp.Ex(Nat, h => Hp.Ex(List<&2, Nt.Wd>, rest => Sp.And({gs == Con{Nt.Wd.adr{h}, rest} : List<&2, Nt.Wd>}, Sp.And(Sp.Le(2n, h), Sp.And(Sp.Le(Nat.add(Sl.Row.most(), h), Me0.Words(pages)), {Gv9.Puts.ok(own9, h, Sl.Row.most()) == True{} : Bool}))))))

def cell.made(+own9: Ow.Own, +u: List<&2, Word(8n)>, +w: List<&2, Nt.Wd>, +r: Nat, +h: Nat, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +len: {Nv.Wds.length(w) == r : Nat}, +all: Me0.All(w), +one: Sp.Le(1n, r), +most: Sp.Le(r, Sl.Row.most()), +lo: Sp.Le(2n, h), +room: Sp.Le(Nat.add(r, h), Me0.Words(pages)), +ok: {Gv9.Puts.ok(own9, h, r) == True{} : Bool}) ->
  {Gv9.State.cell(own9, Me0.St(m, h, gs, pages, max, oks), Nt.Cell.ctor{u, r}, w) == Nt.Made{Nt.Wd.ptr{Nt.Cell.ctor{u, r}, True{}, h, True{}}, Me0.St(Nt.Mem.put(w, m, h), Nat.add(r, h), gs, pages, max, oks)} : Nt.Made}:
  +n = Nv.Wds.length(w)
  +back = {Equal.sym(Nat, n, r, len) : {r == n : Nat}}
  Gv9.cell.of(own9, Me0.St(m, h, gs, pages, max, oks), Nt.Cell.ctor{u, r}, w, Nt.Made{Nt.Wd.ptr{Nt.Cell.ctor{u, r}, True{}, h, True{}}, Me0.St(Nt.Mem.put(w, m, h), Nat.add(r, h), gs, pages, max, oks)}, (%back : {Gv9.Puts.ok(own9, h, _) == True{} : Bool}; ok), Me0.made.if(Nat.is_lt(Nt.Flat.at(), h) && Nat.is_le(Nat.add(n, h), Me0.Words(pages)) && Nt.Cell.fits(Nt.Cell.ctor{u, r}, n, w), Nt.Wd.all_data(w), Nt.Cell.ctor{u, r}, w, r, h, m, gs, pages, max, oks,
    Me0.and.yes(Nat.is_lt(Nt.Flat.at(), h) && Nat.is_le(Nat.add(n, h), Me0.Words(pages)), Nt.Cell.fits(Nt.Cell.ctor{u, r}, n, w),
      Me0.and.yes(Nat.is_lt(Nt.Flat.at(), h), Nat.is_le(Nat.add(n, h), Me0.Words(pages)), K.le.lt(1n, h, lo), (%back : Sp.Le(Nat.add(_, h), Me0.Words(pages)); room)),
      (%Me0.fits.ctor(u, r, n, w) : {_ == True{} : Bool}; Me0.and.yes(Nat.is_eq(r, n) && Nat.is_lt(0n, n) && Nat.is_lt(n, Nu.n16()), Nt.Wd.all_flagged(w),
        Me0.and.yes(Nat.is_eq(r, n) && Nat.is_lt(0n, n), Nat.is_lt(n, Nu.n16()),
          Me0.and.yes(Nat.is_eq(r, n), Nat.is_lt(0n, n), (%back : {Nat.is_eq(r, _) == True{} : Bool}; K.eq.refl(r)), (%back : {Nat.is_lt(0n, _) == True{} : Bool}; K.le.lt(0n, r, one))),
          (%back : {Nat.is_lt(_, Nu.n16()) == True{} : Bool}; K.le.lt(r, Nu.n16(), L.lin([r], L.P{L.C{1n}, L.V{0n}}, L.C{Nu.n16()}, [L.F{L.V{0n}, L.C{8n}}], (most, Unit{}), {==})))),
        L.snd({Nt.Wd.all_data(w) == True{} : Bool}, {Nt.Wd.all_flagged(w) == True{} : Bool}, all)))),
    L.fst({Nt.Wd.all_data(w) == True{} : Bool}, {Nt.Wd.all_flagged(w) == True{} : Bool}, all), len, Me0.data.ctor(u, r, w)))

def Reads(+own9: Ow.Own, t: A.Sh, +v: List<&2, Nt.Wd>, +s: Nt.State, +u: Nt.Res) -> Data:
  match t:
    case A.Sh{_, _, False{}}:
      {u == Nt.Res.ret{A.Row.head(v), s} : Nt.Res}
    case A.Sh{+k, +r, True{}}:
      Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, z => Sp.And({Gv9.State.cell(own9, s, Nt.Cell.ctor{k, r}, v) == Nt.Made{w, z} : Nt.Made}, {u == Nt.Res.ret{w, z} : Nt.Res})))

def Get.run(+own9: Ow.Own, +k: Nat, +w: Nt.Wd, +i: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Sl.Rt.array.get()}, [w, Nt.Wd.num{i}], s, fs)

def Got(+own9: Ow.Own, +t: A.Sh, +ea: List<&2, A.Row()>, +j: Nat, +s: Nt.State, +u: Nt.Res) -> Data:
  Hp.Ex(A.Row(), v => Sp.And({A.Els.get(ea, j) == Some{v} : Maybe<&2, A.Row()>}, Reads(own9, t, v, s, u)))

def Read.does(+own9: Ow.Own, +q: Nat, +t: A.Sh, +b: Nat, +z: Nat, +w: Nt.Wd, +i: Nat, +a: Nat, +v: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Nt.Res, u => Sp.And(D0.Does(own9, Rt.Shape.read(Rt.L(3n), Rt.L(4n), 5n), q, [w, Nt.Wd.num{i}, Nt.Wd.adr{a}, A.Sh.wd(t, b), Nt.Wd.adr{z}], s, fs, u), Reads(own9, t, v, s, u)))

def read.one(+own9: Ow.Own, +q: Nat, +k: List<&2, Word(8n)>, +r: Nat, +b: Nat, +z: Nat, +w: Nt.Wd, +i: Nat, +a: Nat, v: List<&2, Nt.Wd>, s: Nt.State, +fs: List<&2, Nt.Fun>, +e: {1n == r : Nat}, len: {Nv.Wds.length(v) == r : Nat}, at: Me0.Row.here(r, v, Nt.State.flat(s), z)) ->
  Read.does(own9, q, A.Sh{k, r, False{}}, b, z, w, i, a, v, s, fs):
  match v s at:
    case Nil{} +s0 _:
      K.zero.succ(Read.does(own9, q, A.Sh{k, r, False{}}, b, z, w, i, a, Nil{}, s0, fs), 0n, Equal.trans(Nat, 0n, r, 1n, len, Equal.sym(Nat, 1n, r, e)))
    case Con{+x, _} Nt.State{+m, +gs, +pages, +max, +oks} Tuple{Tuple{has, _}, hi}:
      +s1 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +f = Nt.State.flat(s1)
      (Nt.Res.ret{x, s1}, (Inr{({==}, (x, (Ao.fetch(s1, f, Some{Nt.Wd.adr{z}}, z, x, {==}, {==}, (%Equal.sym(Nat, 1n, r, e) : Sp.Le(Nat.add(_, z), A.Flat.end(f)); hi), has), (x, ({==}, {==})))))}, {==}))

def read.row(+own9: Ow.Own, +q: Nat, +k: List<&2, Word(8n)>, +r: Nat, +b: Nat, +z: Nat, +w: Nt.Wd, +i: Nat, +a: Nat, +v: List<&2, Nt.Wd>, s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Me0.Cell.found(fs), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))),
  +sh: Sp.And(Sp.Le(1n, r), Sp.Le(r, Sl.Row.most())), +fine: A.Row.is(r, v), +room: Roomy(own9, s), +steps: Sp.Le(9n, q), +at: Me0.Row.here(r, v, Nt.State.flat(s), z)) -> Read.does(own9, q, A.Sh{k, r, True{}}, b, z, w, i, a, v, s, fs):
  match s sh fine room at:
    case Nt.State{+m, +gs, +pages, +max, +oks} Tuple{+one, +most} Tuple{+len, fv} Tuple{+cm, Tuple{+h, Tuple{+rest, Tuple{+eg, Tuple{+lo, Tuple{+ro, +ok}}}}}} Tuple{in, +hi}:
      %Equal.sym(List<&2, Nt.Wd>, gs, Con{Nt.Wd.adr{h}, rest}, eg) : Read.does(own9, q, A.Sh{k, r, True{}}, b, z, w, i, a, v, Nt.State{m, _, pages, max, oks}, fs)
      +f = Nt.State.flat(Nt.State{m, gs, pages, max, oks})
      +n = Nv.Wds.length(v)
      +t = {Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, b, False{}} : Nt.Wd}
      +w2 = {Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, h, True{}} : Nt.Wd}
      +s2 = {Me0.St(Nt.Mem.put(v, m, h), Nat.add(r, h), rest, pages, max, oks) : Nt.State}
      +rr = {L.lin([r, h, Me0.Words(pages)], L.P{L.V{0n}, L.V{1n}}, L.V{2n}, [L.F{L.V{0n}, L.C{8n}}, L.F{L.P{L.C{8n}, L.V{1n}}, L.V{2n}}], (most, (ro, Unit{})), {==}) : Sp.Le(Nat.add(r, h), Me0.Words(pages))}
      (Nt.Res.ret{w2, s2}, (Inl{({==}, ([t, Nt.Wd.adr{z}, Nt.Wd.num{0n}, Nt.Wd.num{r}], (Ao.cons(Some{t}, t, Nt.Wds.cons(Some{Nt.Wd.adr{z}}, Nt.Wds.cons(Some{Nt.Wd.num{0n}}, Nt.Wds.cons(Nt.Op.run(Nt.Op.size{}, Nt.Wd.none{}, t), Some{Nil{}}))), [Nt.Wd.adr{z}, Nt.Wd.num{0n}, Nt.Wd.num{r}], {==},
            Ao.cons(Some{Nt.Wd.adr{z}}, Nt.Wd.adr{z}, Nt.Wds.cons(Some{Nt.Wd.num{0n}}, Nt.Wds.cons(Nt.Op.run(Nt.Op.size{}, Nt.Wd.none{}, t), Some{Nil{}})), [Nt.Wd.num{0n}, Nt.Wd.num{r}], {==},
              Ao.cons(Some{Nt.Wd.num{0n}}, Nt.Wd.num{0n}, Nt.Wds.cons(Nt.Op.run(Nt.Op.size{}, Nt.Wd.none{}, t), Some{Nil{}}), [Nt.Wd.num{r}], {==},
                Ao.cons(Nt.Op.run(Nt.Op.size{}, Nt.Wd.none{}, t), Nt.Wd.num{r}, Some{Nil{}}, Nil{}, O.fit.yes(Nt.Wd.num{r}, Nt.Nat.fits(r), Ft.below(r, Me0.Words(pages), cm, K.le.trans(r, Nat.add(r, h), Me0.Words(pages), K.le.add(r, h), rr))), {==})))),
          cell.run(own9, q, v, k, True{}, False{}, b, z, 0n, r, h, m, rest, pages, max, oks, f, fs, found, {==}, c, cm, Equal.trans(Nat, Nat.add(n, 0n), n, r, K.add.zero(n), len), hi, lo, one, rr, in,
            (%Equal.sym(Nat, n, r, len) : Sp.Le(1n+_, q); L.lin([r, q], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.V{0n}, L.C{8n}}, L.F{L.C{9n}, L.V{1n}}], (most, (steps, Unit{})), {==})), Gv9.puts.less(own9, h, r, Sl.Row.most(), most, ok)))))}, (w2, (s2, (cell.made(own9, k, v, r, h, m, rest, pages, max, oks, len, Me0.row.all(v, fv), one, most, lo, rr, Gv9.puts.less(own9, h, r, Sl.Row.most(), most, ok)), {==})))))

def read.does(+own9: Ow.Own, +q: Nat, t: A.Sh, +b: Nat, +z: Nat, +w: Nt.Wd, +i: Nat, +a: Nat, +v: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Me0.Cell.found(fs), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))), +sh: A.Sh.fine(t), +fine: A.Row.is(A.Sh.r(t), v), room: Roomy(own9, s), +steps: Sp.Le(9n, q),
  at: Me0.Row.here(A.Sh.r(t), v, Nt.State.flat(s), z)) -> Read.does(own9, q, t, b, z, w, i, a, v, s, fs):
  match t:
    case A.Sh{+k, +r, True{}}:
      read.row(own9, q, k, r, b, z, w, i, a, v, s, fs, found, c, Me0.sh.row(k, r, sh), fine, room, steps, at)
    case A.Sh{+k, +r, False{}}:
      read.one(own9, q, k, r, b, z, w, i, a, v, s, fs, Equal.cong(A.Sh, Nat, x => A.Sh.r(x), A.Sh.one(), A.Sh{k, r, False{}}, Equal.sym(A.Sh, A.Sh{k, r, False{}}, A.Sh.one(), Me0.sh.one(k, r, sh))), L.fst({Nv.Wds.length(v) == r : Nat}, A.Row.fine(v), fine), at)

def get.goes(+own9: Ow.Own, +q: Nat, +a: Nat, +o: Nat, +k0: Nat, +ou: Bool, +i: Nat, +t: A.Sh, +b: Nat, +z: Nat, s: Nt.State, +fs: List<&2, Nt.Fun>, +u: Nt.Res, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.array.get()}) == Some{Rt.Fun.array.get()} : Maybe<&2, Nt.Fun>}, +fa: {Nt.Nat.fits(a) == True{} : Bool}, +fo: {Nt.Nat.fits(o) == True{} : Bool}, +fi: {Nt.Nat.fits(Nat.add(i, o)) == True{} : Bool},
  +in: Ao.In(Nt.State.flat(s), a), +has: A.Is(Nt.Flat.ws(Nt.State.flat(s)), a, A.Sh.wd(t, b)), +find: {Ag0.Find.run(own9, q, a, t, b, Nat.add(i, o), s, fs) == Nt.Res.ret{Nt.Wd.adr{z}, s} : Nt.Res},
  h: D0.Does(own9, Rt.Shape.read(Rt.L(3n), Rt.L(4n), 5n), q, [Nt.Wd.arr{a, o, k0, ou}, Nt.Wd.num{i}, Nt.Wd.adr{a}, A.Sh.wd(t, b), Nt.Wd.adr{z}], s, fs, u)) -> {Get.run(own9, 1n+q, Nt.Wd.arr{a, o, k0, ou}, i, s, fs) == u : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s1 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +w = {Nt.Wd.arr{a, o, k0, ou} : Nt.Wd}
      +tw = A.Sh.wd(t, b)
      +j = {Nt.Exp.op.run(Nt.Op.add{}, Nt.Op.run(Nt.Op.from{}, w, Nt.Wd.none{}), Some{Nt.Wd.num{i}}) : Maybe<&2, Nt.Wd>}
      D0.fun.run(own9, Rt.Fun.array.get(), q, [w, Nt.Wd.num{i}], s1, fs, u, found, {==},
        (Nt.Wd.adr{a}, (O.fit.yes(Nt.Wd.adr{a}, Nt.Nat.fits(a), fa), (tw, (Ao.fetch(s1, Nt.State.flat(s1), Some{Nt.Wd.adr{a}}, a, tw, {==}, {==}, in, has),
          ([Nt.Wd.adr{a}, tw, Nt.Wd.num{Nat.add(i, o)}], (Nt.Wd.adr{z}, (s1, (Ao.cons(Some{Nt.Wd.adr{a}}, Nt.Wd.adr{a}, Nt.Wds.cons(Some{tw}, Nt.Wds.cons(j, Some{Nil{}})), [tw, Nt.Wd.num{Nat.add(i, o)}], {==},
              Ao.cons(Some{tw}, tw, Nt.Wds.cons(j, Some{Nil{}}), [Nt.Wd.num{Nat.add(i, o)}], {==},
                Ao.cons(j, Nt.Wd.num{Nat.add(i, o)}, Some{Nil{}}, Nil{}, Ao.op.at(Nt.Op.add{}, Nt.Op.run(Nt.Op.from{}, w, Nt.Wd.none{}), Some{Nt.Wd.num{i}}, Nt.Wd.num{o}, Nt.Wd.num{i}, Some{Nt.Wd.num{Nat.add(i, o)}}, O.fit.yes(Nt.Wd.num{o}, Nt.Nat.fits(o), fo), {==}, Ao.add(o, i, Nat.add(i, o), {==}, fi)), {==}))),
            (find, h))))))))), {==})

def get.end(+own9: Ow.Own, +q: Nat, +a: Nat, +o: Nat, +k0: Nat, +ou: Bool, +i: Nat, +t: A.Sh, +b: Nat, +z: Nat, +v: List<&2, Nt.Wd>, +ea: List<&2, A.Row()>, +s: Nt.State, +fs: List<&2, Nt.Fun>, f1: {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.array.get()}) == Some{Rt.Fun.array.get()} : Maybe<&2, Nt.Fun>},
  fa: {Nt.Nat.fits(a) == True{} : Bool}, fo: {Nt.Nat.fits(o) == True{} : Bool}, fi: {Nt.Nat.fits(Nat.add(i, o)) == True{} : Bool}, in: Ao.In(Nt.State.flat(s), a), has: A.Is(Nt.Flat.ws(Nt.State.flat(s)), a, A.Sh.wd(t, b)),
  find: {Ag0.Find.run(own9, q, a, t, b, Nat.add(i, o), s, fs) == Nt.Res.ret{Nt.Wd.adr{z}, s} : Nt.Res}, get: {A.Els.get(ea, Nat.add(i, o)) == Some{v} : Maybe<&2, A.Row()>}, h: Read.does(own9, q, t, b, z, Nt.Wd.arr{a, o, k0, ou}, i, a, v, s, fs)) ->
  Got(own9, t, ea, Nat.add(i, o), s, Get.run(own9, 1n+q, Nt.Wd.arr{a, o, k0, ou}, i, s, fs)):
  (+u, (does, reads)) = h
  (v, (get, (%Equal.sym(Nt.Res, Get.run(own9, 1n+q, Nt.Wd.arr{a, o, k0, ou}, i, s, fs), u, get.goes(own9, q, a, o, k0, ou, i, t, b, z, s, fs, u, f1, fa, fo, fi, in, has, find, does)) : Reads(own9, t, v, s, _); reads)))

def get.of(+own9: Ow.Own, +q: Nat, +a: Nat, +o: Nat, +k0: Nat, +ou: Bool, +i: Nat, +ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, +ea: List<&2, A.Row()>, +s: Nt.State, +fs: List<&2, Nt.Fun>, found: Me0.Get.found(fs), +m: Al.Memory(ds, Nt.State.flat(s)),
  word: Ag.Word.at(ds, Nt.Flat.ws(Nt.State.flat(s)), a, A.Sh.wd(t, b)), fine: Sp.And(A.Sh.fine(t), A.Els.fine(A.Sh.r(t), ea)), room: Roomy(own9, s), +steps: Sp.Le(9n, q), +nf: Sp.Le(Nat.add(i, o), A.Flat.end(Nt.State.flat(s))),
  h: Al.Found(ds, A.Sh.r(t), ea, Nat.add(i, o), s, Ag0.Find.run(own9, q, a, t, b, Nat.add(i, o), s, fs))) -> Got(own9, t, ea, Nat.add(i, o), s, Get.run(own9, 1n+q, Nt.Wd.arr{a, o, k0, ou}, i, s, fs)):
  (f1, (_, f3)) = found
  (is0, +held) = word
  (+ft, fe) = fine
  (+v, (+get, (+z, (at, find)))) = h
  (row, hz0) = at
  +hz = {hz0 : Al.Held(ds, z, A.Sh.r(t))}
  +f = Nt.State.flat(s)
  +end = A.Flat.end(f)
  +c = {Ag.memory.cap(ds, f, m) : Ft.Cap(Sp.Pages.most(), end)}
  +ina = {Al.held.in(ds, f, a, 1n, 1n+a, m, held, K.le.refl(1n+a)) : Sp.Le(1n+a, end)}
  get.end(own9, q, a, o, k0, ou, i, t, b, z, v, ea, s, fs, f1, Ft.below(a, end, c, K.le.trans(a, 1n+a, end, L.le.up(1n, a), ina)), Ft.below(o, end, c, L.lin([o, i, end], L.V{0n}, L.V{2n}, [L.F{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}], (nf, Unit{}), {==})), Ft.below(Nat.add(i, o), end, c, nf), ina,
    is0, find, get, read.does(own9, q, t, b, z, Nt.Wd.arr{a, o, k0, ou}, i, a, v, s, fs, f3, c, ft, Ae.fine.get(A.Sh.r(t), ea, Nat.add(i, o), v, fe, get), room, steps, (row, Al.held.in(ds, f, z, A.Sh.r(t), Nat.add(A.Sh.r(t), z), m, hz, K.le.refl(Nat.add(A.Sh.r(t), z))))))

def get.sees(+own9: Ow.Own, +q: Nat, +a: Nat, +o: Nat, +k0: Nat, +ou: Bool, +i: Nat, +ds: List<&2, A.Blk>, +t: A.Sh, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Me0.Get.found(fs), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))), +flat: A.Flat.is(Nt.State.flat(s), ds, max),
  +sees: A.Dir.sees(ds, a, t, ea), +lt: Sp.Le(1n+Nat.add(i, o), A.Els.len(ea)), room: Roomy(own9, s), +steps: Sp.Le(9n+A.Flat.end(Nt.State.flat(s)), q)) -> Got(own9, t, ea, Nat.add(i, o), s, Get.run(own9, 1n+q, Nt.Wd.arr{a, o, k0, ou}, i, s, fs)):
  (+b, (+x, (+has, (+sh, +at)))) = sees
  +f = Nt.State.flat(s)
  +end = A.Flat.end(f)
  +ws = Nt.Flat.ws(f)
  +rd = {Ag.flat.reads(ds, f, max, c, flat) : Ag.Reads(ds, f)}
  +mm = {Ag.reads.memory(ds, f, rd) : Al.Memory(ds, f)}
  +in = {Al.memory.in(ds, f, mm) : A.Dir.in(ds, ws)}
  +is0 = {Ag.dir.is(ds, f, max, b, x, flat, has) : Al.Block.is(x, b, ws, end)}
  get.of(own9, q, a, o, k0, ou, i, ds, t, b, ea, s, fs, found, mm, Ag.blk.word(x, ds, ws, in, a, t, b, ea, Ag.reads.linked(ds, f, b, x, rd, has), has, Al.dir.block(ds, ws, b, x, in, has), sh, at), Me0.blk.fine(x, t, b, ws, a, ea, end, is0, sh, at), room,
    L.lin([end, q], L.C{9n}, L.V{1n}, [L.F{L.P{L.C{9n}, L.V{0n}}, L.V{1n}}], (steps, Unit{}), {==}),
    L.lin([i, o, end, A.Els.len(ea)], L.P{L.V{0n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{3n}}, L.F{L.V{3n}, L.V{2n}}], (lt, (Me0.blk.small(x, b, ws, a, ea, end, is0, at), Unit{})), {==}),
    Ag0.find.run(own9, q, ds, a, t, Nat.add(i, o), b, x, ea, s, fs, Me0.get.find(fs, found), rd, L.le.trim(1n, 9n, end, q, {==}, steps), has, sh, at, lt))

def get.run(+own9: Ow.Own, k: Nat, +a: Nat, +o: Nat, +k0: Nat, +ou: Bool, +i: Nat, +ds: List<&2, A.Blk>, +t: A.Sh, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Me0.Get.found(fs), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))), +flat: A.Flat.is(Nt.State.flat(s), ds, max),
  +sees: A.Dir.sees(ds, a, t, ea), +lt: Sp.Le(1n+Nat.add(i, o), A.Els.len(ea)), room: Roomy(own9, s), +steps: Sp.Le(10n+A.Flat.end(Nt.State.flat(s)), k)) -> Got(own9, t, ea, Nat.add(i, o), s, Get.run(own9, k, Nt.Wd.arr{a, o, k0, ou}, i, s, fs)):
  match k:
    case 0n:
      K.ff(Got(own9, t, ea, Nat.add(i, o), s, Get.run(own9, 0n, Nt.Wd.arr{a, o, k0, ou}, i, s, fs)), steps)
    case 1n+(+q):
      get.sees(own9, q, a, o, k0, ou, i, ds, t, ea, max, s, fs, found, c, flat, sees, lt, room, steps)
