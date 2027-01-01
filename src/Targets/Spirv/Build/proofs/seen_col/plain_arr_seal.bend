# arr_seal.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/arr_seal.bend as Me0
import ./plain_arr_take.bend as Ak0
import ./plain_gc_does.bend as D0
import ../../../../../Compiler/Runtime/proofs/arr_num.bend as An
import ../../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/arr_take.bend as Ak
import ../../../../../Compiler/Runtime/proofs/arr_state.bend as As
import ../../../../../Compiler/Runtime/proofs/arr_fill.bend as Af

def Seal.run(+own9: Gv9.Low, +k: Nat, +b: Nat, +n: Nat, +t: A.Sh, +b0: Nat, +o: Bool, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.array.seal()}, [Nt.Wd.adr{b}, Nt.Wd.num{n}, A.Sh.word(t, b0, o)], s, fs)

def seal.goes(+own9: Gv9.Low, s: Nt.State, u: Nt.State, +q: Nat, +t: A.Sh, +b0: Nat, +o: Bool, +k: Nat, +b: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Seal.code(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +deep: Sp.Le(k, Nt.Flat.depth()), +hi: Sp.Le(Nat.add(Me0.Size(t, Nt.Flat.size(k)), b), A.Flat.end(f)),
  take: {Ak0.Take.run(own9, q, b, Me0.Size(t, Nt.Flat.size(k)), Me0.Seal.s3(s, f, t, Nt.Flat.size(k), b), fs) == Nt.Res.ret{Nt.Wd.num{0n}, u} : Nt.Res}) -> {Seal.run(own9, 1n+q, b, Nt.Flat.size(k), t, b0, o, s, fs) == Nt.Res.ret{Nt.Wd.arr{2n+b, 0n, k, True{}}, u} : Nt.Res}:
  match s u:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nt.State{+m1, +gs1, +pages1, +max1, +oks1}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +u0 = {Nt.State{m1, gs1, pages1, max1, oks1} : Nt.State}
      +n = Nt.Flat.size(k)
      +r = A.Sh.r(t)
      +end = A.Flat.end(f)
      +z = Me0.Size(t, n)
      +f1 = Me0.Seal.f1(f, b)
      +f2 = Me0.Seal.f2(f, n, b)
      +f3 = Me0.Seal.f3(f, t, n, b)
      +s1 = Ao.With(s0, f1)
      +s2 = Ao.With(s1, f2)
      +wb = {Nt.Wd.adr{b} : Nt.Wd}
      +wn = {Nt.Wd.num{n} : Nt.Wd}
      +t0 = A.Sh.word(t, b0, o)
      +hz = {hi : Sp.Le(Nat.add(3n+Nat.mul(n, r), b), end)}
      +in2 = {L.le.skip(3n, Nat.mul(n, r), b, end, hz) : Sp.Le(3n+b, end)}
      +in1 = {K.le.trans(2n+b, 3n+b, end, L.le.up(1n, 2n+b), in2) : Sp.Le(2n+b, end)}
      +in0 = {K.le.trans(1n+b, 2n+b, end, L.le.up(1n, 1n+b), in1) : Sp.Le(1n+b, end)}
      +fp = {Ft.below(2n+b, end, c, in1) : {Nt.Nat.fits(2n+b) == True{} : Bool}}
      +ep = Nt.Op.run(Nt.Op.plus{}, wb, Nt.Wd.num{2n})
      +hp = {Ao.plus(b, 2n, 2n+b, {==}, fp) : {ep == Some{Nt.Wd.adr{2n+b}} : Maybe<&2, Nt.Wd>}}
      +er = Nt.Op.run(Nt.Op.size{}, Nt.Wd.none{}, t0)
      +fr = {Ft.below(r, end, c, K.le.trans(r, z, end, L.tr(r, Nat.mul(n, r), 3n+Nat.mul(n, r), Me0.row.le(k, r), L.le.up(3n, Nat.mul(n, r))), K.le.trans(z, Nat.add(z, b), end, K.le.add(z, b), hi))) : {Nt.Nat.fits(r) == True{} : Bool}}
      +hr = {Me0.sh.size(t, b0, o, fr) : {er == Some{Nt.Wd.num{r}} : Maybe<&2, Nt.Wd>}}
      +es = {Me0.size.exp(er, Some{wn}, r, n, hr, {==}, Ft.below(z, end, c, K.le.trans(z, Nat.add(z, b), end, K.le.add(z, b), hi))) : {Me0.Size.exp(er, Some{wn}) == Some{Nt.Wd.num{z}} : Maybe<&2, Nt.Wd>}}
      D0.fun.run(own9, Rt.Fun.array.seal(), q, [wb, wn, t0], s0, fs, Nt.Res.ret{Nt.Wd.arr{2n+b, 0n, k, True{}}, u0}, found, {==},
        (Nt.Wd.num{2n+b}, (s1, (Ao.op.at(Nt.Op.span{}, ep, Some{Nt.Wd.adr{0n}}, Nt.Wd.adr{2n+b}, Nt.Wd.adr{0n}, Some{Nt.Wd.num{2n+b}}, hp, {==}, Ao.num.adr(2n+b, fp)), (Ao.store(s0, f, Some{wb}, b, Nt.Wd.num{2n+b}, hf, {==}, in0),
          (wn, (s2, ({==}, (Ao.store(s1, f1, Nt.Op.run(Nt.Op.plus{}, wb, Nt.Wd.num{1n}), 1n+b, wn, Ao.flat.with(s0, f1), Ao.plus(b, 1n, 1n+b, {==}, Ft.below(1n+b, end, c, in0)), in1),
            (A.Sh.wd(t, b), (Ao.With(s2, f3), (Ao.op.at(Nt.Op.share{}, Nt.Exp.op.run(Nt.Op.move{}, Some{t0}, Some{wb}), Some{Nt.Wd.none{}}, A.Sh.word(t, b, o), Nt.Wd.none{}, Some{A.Sh.wd(t, b)}, Ao.op.at(Nt.Op.move{}, Some{t0}, Some{wb}, t0, wb, Some{A.Sh.word(t, b, o)}, {==}, {==}, Me0.move.exp(t, b0, o, b, Ft.eight(b, end, c, in0))), {==}, Me0.share.exp(t, b, o, Nt.Wd.none{}, Ft.eight(b, end, c, in0))), (Ao.store(s2, f2, ep, 2n+b, A.Sh.wd(t, b), Ao.flat.with(s1, f2), hp, in2),
              ([wb, Nt.Wd.num{z}], (Nt.Wd.num{0n}, (u0, (Ao.cons(Some{wb}, wb, Nt.Wds.cons(Me0.Size.exp(er, Some{wn}), Some{Nil{}}), [Nt.Wd.num{z}], {==}, Ao.cons(Me0.Size.exp(er, Some{wn}), Nt.Wd.num{z}, Some{Nil{}}, Nil{}, es, {==})), (take,
                (Nt.Wd.arr{2n+b, 0n, k, True{}}, (Ao.op.at(Nt.Op.arr{}, ep, Some{wn}, Nt.Wd.adr{2n+b}, wn, Some{Nt.Wd.arr{2n+b, 0n, k, True{}}}, hp, {==}, An.whole(2n+b, k, deep, Ft.eight(2n+b, end, c, in2))), {==}))))))))))))))))))), {==})

def seal.of(+own9: Gv9.Low, +q: Nat, +t: A.Sh, +b0: Nat, +o: Bool, +k: Nat, +es: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +b: Nat, +fs: List<&2, Nt.Fun>, +found: Me0.Seal.code(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +deep: Sp.Le(k, Nt.Flat.depth()), +hi: Sp.Le(Nat.add(Me0.Size(t, Nt.Flat.size(k)), b), A.Flat.end(f)),
  h: Ak.Taken(ds, max, Me0.Seal.s3(s, f, t, Nt.Flat.size(k), b), Ak0.Take.run(own9, q, b, Me0.Size(t, Nt.Flat.size(k)), Me0.Seal.s3(s, f, t, Nt.Flat.size(k), b), fs), b, Me0.New(t, k, es))) -> Me0.Done(ds, max, s, Seal.run(own9, 1n+q, b, Nt.Flat.size(k), t, b0, o, s, fs), k, b, Me0.New(t, k, es)):
  (+u, (e, (mv, more))) = h
  (u, (seal.goes(own9, s, u, q, t, b0, o, k, b, f, fs, found, hf, c, deep, hi, e), (As.moves.trans(s, Me0.Seal.s3(s, f, t, Nt.Flat.size(k), b), u, Me0.s3.moves(s, f, t, Nt.Flat.size(k), b), mv), more)))

def seal.is(+own9: Gv9.Low, +q: Nat, +t: A.Sh, +b0: Nat, +o: Bool, +k: Nat, +es: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +b: Nat, +fs: List<&2, Nt.Fun>, found: Me0.Seal.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +flat: A.Flat.is(f, ds, max), +place: Af.Place(ds, Nt.Flat.ws(f), Me0.Size(t, Nt.Flat.size(k)), b), +fresh: Me0.Fresh(t, k, es), +els: A.Els.in(A.Sh.r(t), es, Nt.Flat.ws(f), 3n+b), +hi: Sp.Le(Nat.add(Me0.Size(t, Nt.Flat.size(k)), b), A.Flat.end(f))) ->
  Me0.Done(ds, max, s, Seal.run(own9, 2n+q, b, Nt.Flat.size(k), t, b0, o, s, fs), k, b, Me0.New(t, k, es)):
  (code, take) = found
  (_, (+deep, _)) = fresh
  +n = Nt.Flat.size(k)
  +z = Me0.Size(t, n)
  +s3 = Me0.Seal.s3(s, f, t, n, b)
  seal.of(own9, 1n+q, t, b0, o, k, es, ds, max, s, f, b, fs, code, hf, c, deep, hi, Ak0.take.run(own9, q, Me0.New(t, k, es), b, z, Me0.Head(t, n, b), ds, max, s3, f, fs, take, Me0.s3.flat(s, f, t, n, b), c, +a => +zs => Unit{}, flat, place,
    Me0.head.inside(t, n, b, Nat.add(z, b), Me0.size.head(t, n, b)), Me0.new.ready(t, k, es, b, Nt.Flat.ws(f), fresh, els), hi))
