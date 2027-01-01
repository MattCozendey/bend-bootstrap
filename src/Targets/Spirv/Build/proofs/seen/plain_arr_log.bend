# arr_log.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/arr_log.bend as Me0
import ./plain_arr_gap.bend as Arg0
import ./plain_gc_does.bend as D0
import ./plain_arr_room.bend as Ar0
import ./plain_arr_take.bend as Ak0
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/arr_take.bend as Ak
import ../../../../../Compiler/Runtime/proofs/arr_mem.bend as Am
import ../../../../../Compiler/Runtime/proofs/arr_room.bend as Ar
import ../../../../../Compiler/Runtime/proofs/arr_state.bend as As
import ../../../../../Compiler/Runtime/proofs/arr_gap.bend as Arg
import ../../../../../Compiler/Runtime/proofs/gc_num.bend as Gn
import ../../../../../Shared/proofs/nums.bend as Nu
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../../Compiler/Runtime/proofs/arr_dir.bend as Ad
import ../../../../../Compiler/Runtime/proofs/arr_look.bend as Al
import ../../../../../Compiler/Runtime/proofs/arr_get.bend as Ag

def Chunk.run(+own9: Ow.Own, +k: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.array.chunk()}, [], s, fs)

def size.exps(+own9: Ow.Own, s: Nt.State) -> {Gv9.State.exps(own9, s, [Rt.N(Rt.Log.chunk())], Nil{}) == Some{[Nt.Wd.num{Rt.Log.chunk()}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}

def chunk.head(+own9: Ow.Own, +q: Nat, +w: Nt.Wd, +s: Nt.State, +u: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res, +found: Me0.Chunk.code(fs), +e: {Arg0.Room.run(own9, q, Rt.Log.chunk(), s, fs) == Nt.Res.ret{w, u} : Nt.Res}, h: D0.Does(own9, Me0.Chunk.rest(), q, [w], u, fs, o)) -> {Chunk.run(own9, 1n+q, s, fs) == o : Nt.Res}:
  D0.fun.run(own9, Rt.Fun.array.chunk(), q, [], s, fs, o, found, {==}, ([Nt.Wd.num{Rt.Log.chunk()}], (w, (u, (size.exps(own9, s), (e, h))))), {==})

def chunk.none(+own9: Ow.Own, +q: Nat, +u: Nt.State, +fs: List<&2, Nt.Fun>) -> D0.Does(own9, Me0.Chunk.rest(), q, [Nt.Wd.none{}], u, fs, Nt.Res.ret{Nt.Wd.none{}, u}):
  Inl{(Ar0.none.test(own9, u, 0n, Nt.Wd.none{}, True{}, [Nt.Wd.none{}], {==}, {==}), Ar0.ret.does(own9, u, q, Nt.Wd.none{}, [Nt.Wd.none{}], fs))}

def chunk.some(+own9: Ow.Own, +q: Nat, +c: Nat, u: Nt.State, v: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +hf: {Nt.State.flat(u) == f : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +hi: Sp.Le(3n+c, A.Flat.end(f)), +five: Sp.Le(6n, A.Flat.end(Nt.State.flat(v))),
  take: {Ak0.Take.run(own9, q, c, Rt.Log.chunk(), Me0.Chunk.s3(u, f, Rt.Log.chunk(), c), fs) == Nt.Res.ret{Nt.Wd.num{0n}, v} : Nt.Res}) -> D0.Does(own9, Me0.Chunk.rest(), q, [Nt.Wd.num{c}], u, fs, Nt.Res.ret{Nt.Wd.adr{c}, Me0.Chunk.v(v, c)}):
  match u v:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nt.State{+m1, +gs1, +pages1, +max1, +oks1}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +v0 = {Nt.State{m1, gs1, pages1, max1, oks1} : Nt.State}
      +z = Rt.Log.chunk()
      +end = A.Flat.end(f)
      +wc = {Nt.Wd.num{c} : Nt.Wd}
      +f1 = Me0.Chunk.f1(f, c)
      +f2 = Me0.Chunk.f2(f, z, c)
      +f3 = Me0.Chunk.f3(f, z, c)
      +s1 = Ao.With(s0, f1)
      +s2 = Ao.With(s1, f2)
      +in1 = {K.le.trans(2n+c, 3n+c, end, L.le.up(1n, 2n+c), hi) : Sp.Le(2n+c, end)}
      +in0 = {K.le.trans(1n+c, 2n+c, end, L.le.up(1n, 1n+c), in1) : Sp.Le(1n+c, end)}
      +fc = {Ft.below(c, end, cap, K.le.trans(c, 1n+c, end, L.le.up(1n, c), in0)) : {Nt.Nat.fits(c) == True{} : Bool}}
      +ec = Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, wc)
      +hc = {Me0.adr.exp(c, fc) : {ec == Some{Nt.Wd.adr{c}} : Maybe<&2, Nt.Wd>}}
      Inr{(Ar0.none.test(own9, s0, 0n, wc, False{}, [wc], {==}, {==}), (Nt.Wd.num{1n}, (s1, ({==}, (Ao.store(s0, f, ec, c, Nt.Wd.num{1n}, hf, hc, in0),
        (Nt.Wd.num{z}, (s2, ({==}, (Ao.store(s1, f1, Nt.Exp.op.run(Nt.Op.plus{}, ec, Some{Nt.Wd.num{1n}}), 1n+c, Nt.Wd.num{z}, Ao.flat.with(s0, f1), Me0.adr.plus(c, 1n, fc, Ft.below(1n+c, end, cap, in0)), in1),
          (Nt.Wd.num{3n+c}, (Ao.With(s2, f3), (Ao.add(c, 3n, 3n+c, {==}, Ft.below(3n+c, end, cap, hi)), (Ao.store(s2, f2, Nt.Exp.op.run(Nt.Op.plus{}, ec, Some{Nt.Wd.num{2n}}), 2n+c, Nt.Wd.num{3n+c}, Ao.flat.with(s1, f2), Me0.adr.plus(c, 2n, fc, Ft.below(2n+c, end, cap, in1)), hi),
            ([Nt.Wd.adr{c}, Nt.Wd.num{z}], (Nt.Wd.num{0n}, (v0, (Ao.cons(ec, Nt.Wd.adr{c}, Some{[Nt.Wd.num{z}]}, [Nt.Wd.num{z}], hc, {==}), (take,
              (wc, (Me0.Chunk.v(v0, c), ({==}, (Ao.store(v0, Nt.State.flat(v0), Some{Nt.Wd.adr{5n}}, 5n, wc, {==}, {==}, five), (Nt.Wd.adr{c}, (hc, {==}))))))))))))))))))))))))}

def chunk.done(+own9: Ow.Own, +q: Nat, +n: Nat, +m: Nat, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +u: Nt.State, +fs: List<&2, Nt.Fun>, +found: Me0.Chunk.found(fs), +le: Sp.Le(n, m), +c: Nat, +mv: As.Moves(s, u),
  +ra: {Arg0.Room.run(own9, 1n+q, Rt.Log.chunk(), s, fs) == Nt.Res.ret{Nt.Wd.num{c}, u} : Nt.Res}, +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(u))), +hi: Sp.Le(3n+c, A.Flat.end(Nt.State.flat(u))),
  h: Ak.Taken(ds, max, Me0.Chunk.s3(u, Nt.State.flat(u), Rt.Log.chunk(), c), Ak0.Take.run(own9, 1n+q, c, Rt.Log.chunk(), Me0.Chunk.s3(u, Nt.State.flat(u), Rt.Log.chunk(), c), fs), c, Me0.New(m))) -> Me0.Got(ds, max, n, s, Chunk.run(own9, 2n+q, s, fs)):
  (+v, (+e, (mt, (+xs, (+flat, (+has, af)))))) = h
  +f = Nt.State.flat(u)
  +g = Nt.State.flat(v)
  +z = Rt.Log.chunk()
  +five = {K.le.trans(6n, A.Dir.end(xs), A.Flat.end(g), K.le.trans(6n, 8n, A.Dir.end(xs), {==}, Am.end.low(xs)), Ar.flat.end(g, xs, max, flat)) : Sp.Le(6n, A.Flat.end(g))}
  (Me0.Chunk.v(v, c), (Ak.step.moves(s, v, Ao.Wrote(g, 5n, Nt.Wd.num{c}), As.moves.trans(s, u, v, mv, As.moves.trans(u, Me0.Chunk.s3(u, f, z, c), v, Me0.s3.moves(u, f, z, c), mt))),
    Inr{(c, (chunk.head(own9, 1n+q, Nt.Wd.num{c}, s, u, fs, Nt.Res.ret{Nt.Wd.adr{c}, Me0.Chunk.v(v, c)}, Me0.chunk.code(fs, found), ra, chunk.some(own9, 1n+q, c, u, v, f, fs, {==}, cap, hi, five, e)),
      (xs, (m, (Nil{}, ((%Equal.sym(Nt.Wd, Nt.State.flat(Me0.Chunk.v(v, c)), Ao.Wrote(g, 5n, Nt.Wd.num{c}), Ao.flat.with(v, Ao.Wrote(g, 5n, Nt.Wd.num{c}))) : A.Flat.is(_, xs, max); Me0.flat.use(g, xs, max, c, m, Nil{}, has, flat)),
        (has, (L.lin([n, m, c], L.P{L.V{0n}, L.P{L.C{3n}, L.V{2n}}}, L.P{L.C{3n}, L.P{L.V{1n}, L.V{2n}}}, [L.F{L.V{0n}, L.V{1n}}], (le, Unit{}), {==}), af))))))))}))

def chunk.end(+own9: Ow.Own, +q: Nat, +n: Nat, +m: Nat, +e: {3n+m == Rt.Log.chunk() : Nat}, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Me0.Chunk.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +le: Sp.Le(n, m), h: Arg.Roomed(ds, max, Rt.Log.chunk(), s, Arg0.Room.run(own9, 1n+q, Rt.Log.chunk(), s, fs))) ->
  Me0.Got(ds, max, n, s, Chunk.run(own9, 2n+q, s, fs)):
  match h:
    case Tuple{+x, Tuple{+u, Tuple{ra, Tuple{mv, Tuple{is0, Inl{e0}}}}}}:
      +r1 = {(%e0 : {Arg0.Room.run(own9, 1n+q, Rt.Log.chunk(), s, fs) == Nt.Res.ret{_, u} : Nt.Res}; ra) : {Arg0.Room.run(own9, 1n+q, Rt.Log.chunk(), s, fs) == Nt.Res.ret{Nt.Wd.none{}, u} : Nt.Res}}
      (u, (mv, Inl{(chunk.head(own9, 1n+q, Nt.Wd.none{}, s, u, fs, Nt.Res.ret{Nt.Wd.none{}, u}, L.fst(Me0.Chunk.code(fs), Sp.And(Arg.Room.found(fs), Ak.Take.found(fs)), found), r1, chunk.none(own9, 1n+q, u, fs)), is0)}))
    case Tuple{+x, Tuple{+u, Tuple{ra, Tuple{+mv, Tuple{+flat, Inr{Tuple{+c, Tuple{e0, Tuple{place, hi0}}}}}}}}}:
      +z = Rt.Log.chunk()
      +f = Nt.State.flat(u)
      +hi = {hi0 : Sp.Le(Nat.add(z, c), A.Flat.end(f))}
      +r1 = {(%e0 : {Arg0.Room.run(own9, 1n+q, z, s, fs) == Nt.Res.ret{_, u} : Nt.Res}; ra) : {Arg0.Room.run(own9, 1n+q, z, s, fs) == Nt.Res.ret{Nt.Wd.num{c}, u} : Nt.Res}}
      +cap = As.flat.cap(f, ds, max, hm, flat)
      +y = Me0.New(m)
      +es = Equal.sym(Nat, 3n+m, z, e)
      +three = {(%e : Sp.Le(3n, _); K.le.of_zero(m)) : Sp.Le(3n, z)}
      +s3 = Me0.Chunk.s3(u, f, z, c)
      chunk.done(own9, q, n, m, ds, max, s, u, fs, found, le, c, mv, r1, cap, L.lin([Rt.Log.chunk(), c, A.Flat.end(f)], L.P{L.C{3n}, L.V{1n}}, L.V{2n}, [L.F{L.C{3n}, L.V{0n}}, L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}], (three, (hi, Unit{})), {==}),
        Ak0.take.run(own9, q, y, c, z, Me0.Head(z, c), ds, max, s3, f, fs, Me0.chunk.take(fs, found), Me0.s3.flat(u, f, z, c), cap, +a => +zs => Unit{}, flat, place, Me0.head.inside(z, c, three), (%e : Ak.Ready(y, c, _, Am.Puts(Me0.Head(_, c), Nt.Flat.ws(f))); Me0.head.ready(m, c, Nt.Flat.ws(f))), hi))

def chunk.run(+own9: Ow.Own, +q: Nat, +n: Nat, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Chunk.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max),
  +le: Sp.Le(n, Nu.n4093()), +steps: Sp.Le(Nat.add(max, A.Dir.end(ds)), 1n+q)) -> Me0.Got(ds, max, n, s, Chunk.run(own9, 2n+q, s, fs)):
  chunk.end(own9, q, n, Nu.n4093(), {==}, ds, max, s, fs, found, hm, le, Arg0.room.run(own9, 1n+q, Rt.Log.chunk(), ds, max, fs, Me0.chunk.room(fs, found), hm, Gn.lit.le(4096, Sp.Ask.most(), {==}), s, f, hf, hx, flat, steps))

def Log.run(+own9: Ow.Own, +k: Nat, +n: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.array.log()}, [Nt.Wd.num{n}], s, fs)

def log.none(+own9: Ow.Own, s: Nt.State, +q: Nat, +n: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +o: Nt.Res, +found: Me0.Log.code(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +in5: Sp.Le(6n, A.Flat.end(f)), +i5: A.Is(Nt.Flat.ws(f), 5n, Nt.Wd.num{0n}), h: {Chunk.run(own9, q, s, fs) == o : Nt.Res}) -> {Log.run(own9, 1n+q, n, s, fs) == o : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      D0.fun.run(own9, Rt.Fun.array.log(), q, [Nt.Wd.num{n}], s0, fs, o, found, {==},
        (Nt.Wd.num{0n}, (Ao.fetch(s0, f, Some{Nt.Wd.adr{5n}}, 5n, Nt.Wd.num{0n}, hf, {==}, in5, i5), Inl{({==}, (Nil{}, ({==}, h)))})), {==})

def log.arm(+own9: Ow.Own, +q: Nat, s: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res, +n: Nat, +c: Nat, +m: Nat, +e: Nat, +hx: {Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}) == Some{Nt.Wd.num{Nat.add(3n+m, c)}} : Maybe<&2, Nt.Wd>},
  +hy: {Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{e}, Nt.Wd.num{n}) == Some{Nt.Wd.num{Nat.add(n, e)}} : Maybe<&2, Nt.Wd>}, +fc: {Nt.Nat.fits(c) == True{} : Bool},
  h: Sp.Alt(Sp.And({Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{Nat.add(3n+m, c)}, Nt.Wd.num{Nat.add(n, e)}) == Some{True{}} : Maybe<&2, Bool>}, {Chunk.run(own9, q, s, fs) == o : Nt.Res}),
    Sp.And({Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{Nat.add(3n+m, c)}, Nt.Wd.num{Nat.add(n, e)}) == Some{False{}} : Maybe<&2, Bool>}, {Nt.Res.ret{Nt.Wd.adr{c}, s} == o : Nt.Res}))) -> D0.Does(own9, Me0.Log.tail(), q, [Nt.Wd.num{n}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}, Nt.Wd.num{e}], s, fs, o):
  match s h:
    case Nt.State{_, _, _, _, _} Inl{Tuple{t, run}}:
      Inl{(Ao.test.at(Nt.Test.lt{}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}), Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{e}, Nt.Wd.num{n}), Nt.Wd.num{Nat.add(3n+m, c)}, Nt.Wd.num{Nat.add(n, e)}, Some{True{}}, hx, hy, t), (Nil{}, ({==}, run)))}
    case Nt.State{_, _, _, _, _} Inr{Tuple{t, run}}:
      Inr{(Ao.test.at(Nt.Test.lt{}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}), Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{e}, Nt.Wd.num{n}), Nt.Wd.num{Nat.add(3n+m, c)}, Nt.Wd.num{Nat.add(n, e)}, Some{False{}}, hx, hy, t), (Nt.Wd.adr{c}, (Me0.adr.exp(c, fc), run)))}

def log.some(+own9: Ow.Own, s: Nt.State, +q: Nat, +n: Nat, +c: Nat, +m: Nat, +e: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +o: Nt.Res, +found: Me0.Log.code(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +in5: Sp.Le(6n, A.Flat.end(f)), +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +i5: A.Is(Nt.Flat.ws(f), 5n, Nt.Wd.num{c}), +i1: A.Is(Nt.Flat.ws(f), 1n+c, Nt.Wd.num{3n+m}), +i2: A.Is(Nt.Flat.ws(f), 2n+c, Nt.Wd.num{e}), +low: Sp.Le(8n, c), +hi: Sp.Le(Nat.add(3n+m, c), A.Flat.end(f)), +fe: {Nt.Nat.fits(Nat.add(n, e)) == True{} : Bool},
  h: Sp.Alt(Sp.And({Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{Nat.add(3n+m, c)}, Nt.Wd.num{Nat.add(n, e)}) == Some{True{}} : Maybe<&2, Bool>}, {Chunk.run(own9, q, s, fs) == o : Nt.Res}),
    Sp.And({Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{Nat.add(3n+m, c)}, Nt.Wd.num{Nat.add(n, e)}) == Some{False{}} : Maybe<&2, Bool>}, {Nt.Res.ret{Nt.Wd.adr{c}, s} == o : Nt.Res}))) -> {Log.run(own9, 1n+q, n, s, fs) == o : Nt.Res}:
  match s h:
    case Nt.State{+mm, +gs, +pages, +max, +oks} +h:
      +s0 = {Nt.State{mm, gs, pages, max, oks} : Nt.State}
      +end = A.Flat.end(f)
      +in2 = {L.lin([c, m, end], L.P{L.C{3n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.P{L.C{3n}, L.V{1n}}, L.V{0n}}, L.V{2n}}], (hi, Unit{}), {==}) : Sp.Le(3n+c, end)}
      +in1 = {K.le.trans(2n+c, 3n+c, end, L.le.up(1n, 2n+c), in2) : Sp.Le(2n+c, end)}
      +fc = {Ft.below(c, end, cap, K.le.trans(c, 3n+c, end, L.le.up(3n, c), in2)) : {Nt.Nat.fits(c) == True{} : Bool}}
      +ec = Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{c})
      +ex = Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{c}, Nt.Wd.num{3n+m})
      +ey = Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{e}, Nt.Wd.num{n})
      +hx = {Ao.add(c, 3n+m, Nat.add(3n+m, c), {==}, Ft.below(Nat.add(3n+m, c), end, cap, hi)) : {ex == Some{Nt.Wd.num{Nat.add(3n+m, c)}} : Maybe<&2, Nt.Wd>}}
      +hy = {Ao.add(e, n, Nat.add(n, e), {==}, fe) : {ey == Some{Nt.Wd.num{Nat.add(n, e)}} : Maybe<&2, Nt.Wd>}}
      D0.fun.run(own9, Rt.Fun.array.log(), q, [Nt.Wd.num{n}], s0, fs, o, found, {==},
        (Nt.Wd.num{c}, (Ao.fetch(s0, f, Some{Nt.Wd.adr{5n}}, 5n, Nt.Wd.num{c}, hf, {==}, in5, i5), Inr{(O.some(Bool, Nat.is_eq(c, 0n), False{}, M.ne.gt(c, 0n, K.le.trans(1n, 8n, c, {==}, low))),
          (Nt.Wd.num{3n+m}, (Ao.fetch(s0, f, Nt.Exp.op.run(Nt.Op.plus{}, ec, Some{Nt.Wd.num{1n}}), 1n+c, Nt.Wd.num{3n+m}, hf, Me0.adr.plus(c, 1n, fc, Ft.below(1n+c, end, cap, K.le.trans(1n+c, 2n+c, end, L.le.up(1n, 1n+c), in1))), in1, i1),
            (Nt.Wd.num{e}, (Ao.fetch(s0, f, Nt.Exp.op.run(Nt.Op.plus{}, ec, Some{Nt.Wd.num{2n}}), 2n+c, Nt.Wd.num{e}, hf, Me0.adr.plus(c, 2n, fc, Ft.below(2n+c, end, cap, in1)), in2, i2),
              log.arm(own9, q, s0, fs, o, n, c, m, e, hx, hy, fc, h))))))})), {==})

def log.pick(+own9: Ow.Own, +q: Nat, +n: Nat, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Log.code(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +flat: A.Flat.is(f, ds, max), +new: Me0.Got(ds, max, n, s, Chunk.run(own9, q, s, fs)),
  +c: Nat, +m: Nat, +vs: List<&2, A.Ent>, +has: A.Dir.has(ds, c, A.Log{m, vs}), +i5: A.Is(Nt.Flat.ws(f), 5n, Nt.Wd.num{c}), +i1: A.Is(Nt.Flat.ws(f), 1n+c, Nt.Wd.num{3n+m}), +i2: A.Is(Nt.Flat.ws(f), 2n+c, Nt.Wd.num{A.Ents.end(vs, c)}), +low: Sp.Le(8n, c), +hi: Sp.Le(Nat.add(3n+m, c), A.Flat.end(f)),
  +fe: {Nt.Nat.fits(Nat.add(n, A.Ents.end(vs, c))) == True{} : Bool}, +five: Sp.Le(6n, A.Flat.end(f)), cmp: Sp.Alt(Sp.Le(Nat.add(n, A.Ents.end(vs, c)), Nat.add(3n+m, c)), Sp.Le(1n+Nat.add(3n+m, c), Nat.add(n, A.Ents.end(vs, c))))) -> Me0.Got(ds, max, n, s, Log.run(own9, 1n+q, n, s, fs)):
  match cmp:
    case Inl{+room}:
      (s, (As.moves.refl(s), Inr{(c, (log.some(own9, s, q, n, c, m, A.Ents.end(vs, c), f, fs, Nt.Res.ret{Nt.Wd.adr{c}, s}, found, hf, five, cap, i5, i1, i2, low, hi, fe, Inr{(O.less.no(Nat.add(3n+m, c), Nat.add(n, A.Ents.end(vs, c)), room), {==})}),
        (ds, (m, (vs, ((%Equal.sym(Nt.Wd, Nt.State.flat(s), f, hf) : A.Flat.is(_, ds, max); flat), (has, (room, Ad.stay.refl(ds)))))))))}))
    case Inr{+none}:
      Me0.got.of(ds, max, n, s, Chunk.run(own9, q, s, fs), Log.run(own9, 1n+q, n, s, fs), new, +o => g => log.some(own9, s, q, n, c, m, A.Ents.end(vs, c), f, fs, o, found, hf, five, cap, i5, i1, i2, low, hi, fe, Inl{(O.less.yes(Nat.add(3n+m, c), Nat.add(n, A.Ents.end(vs, c)), none), g)}))

def log.chunk(+own9: Ow.Own, +q: Nat, +n: Nat, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Log.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +flat: A.Flat.is(f, ds, max), +le: Sp.Le(n, Nu.n4093()), +new: Me0.Got(ds, max, n, s, Chunk.run(own9, q, s, fs)),
  +c: Nat, +m: Nat, +vs: List<&2, A.Ent>, +has: A.Dir.has(ds, c, A.Log{m, vs}), +i5: A.Is(Nt.Flat.ws(f), 5n, Nt.Wd.num{c}), at: Al.Block.is(A.Log{m, vs}, c, Nt.Flat.ws(f), A.Flat.end(f)), cmp: Sp.Alt(Sp.Le(Nat.add(n, A.Ents.end(vs, c)), Nat.add(3n+m, c)), Sp.Le(1n+Nat.add(3n+m, c), Nat.add(n, A.Ents.end(vs, c))))) ->
  Me0.Got(ds, max, n, s, Log.run(own9, 1n+q, n, s, fs)):
  (((fine0, _), (_, (i1, (i2, _)))), (low, hi0)) = at
  +fine = {fine0 : Sp.Le(A.Ents.end(vs, c), 3n+Nat.add(m, c))}
  +hi = {hi0 : Sp.Le(Nat.add(3n+m, c), A.Flat.end(f))}
  +e = A.Ents.end(vs, c)
  +end = A.Flat.end(f)
  +fe = {Ft.near(Nat.add(n, e), end, cap, Me0.near.sum(n, e, m, c, end, U32.to_nat(Sp.Ask.most()), Me0.few.ask(n, le), fine, hi)) : {Nt.Nat.fits(Nat.add(n, e)) == True{} : Bool}}
  log.pick(own9, q, n, ds, max, s, f, fs, Me0.log.code(fs, found), hf, cap, flat, new, c, m, vs, has, i5, i1, i2, low, hi, fe, Me0.flat.five(f, ds, max, flat), cmp)

def log.at(+own9: Ow.Own, +q: Nat, +n: Nat, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Log.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +flat: A.Flat.is(f, ds, max), +le: Sp.Le(n, Nu.n4093()),
  +new: Me0.Got(ds, max, n, s, Chunk.run(own9, q, s, fs)), at: A.Chunk.at(ds, Nt.Flat.ws(f))) -> Me0.Got(ds, max, n, s, Log.run(own9, 1n+q, n, s, fs)):
  match at:
    case Inl{+i5}:
      Me0.got.of(ds, max, n, s, Chunk.run(own9, q, s, fs), Log.run(own9, 1n+q, n, s, fs), new, +o => e => log.none(own9, s, q, n, f, fs, o, Me0.log.code(fs, found), hf, Me0.flat.five(f, ds, max, flat), i5, e))
    case Inr{Tuple{+c, Tuple{+m, Tuple{+vs, Tuple{+has, +i5}}}}}:
      log.chunk(own9, q, n, ds, max, s, f, fs, found, hf, As.flat.cap(f, ds, max, hm, flat), flat, le, new, c, m, vs, has, i5, Ag.dir.is(ds, f, max, c, A.Log{m, vs}, flat, has), M.le.or(Nat.add(n, A.Ents.end(vs, c)), Nat.add(3n+m, c)))

def log.run(+own9: Ow.Own, +q: Nat, +n: Nat, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Log.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max),
  +le: Sp.Le(n, Nu.n4093()), +steps: Sp.Le(Nat.add(max, A.Dir.end(ds)), 1n+q)) -> Me0.Got(ds, max, n, s, Log.run(own9, 3n+q, n, s, fs)):
  log.at(own9, 2n+q, n, ds, max, s, f, fs, found, hm, hf, flat, le, chunk.run(own9, q, n, ds, max, s, f, fs, Me0.log.chunks(fs, found), hm, hf, hx, flat, le, steps), Me0.flat.chunk(f, ds, max, flat))
