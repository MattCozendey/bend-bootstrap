# arr_gap.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Runtime/proofs/arr_gap.bend as Me0
import ./plain_gc_does.bend as D0
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/arr_get.bend as Ag
import ../../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../../Compiler/Runtime/proofs/arr_seal.bend as Ase
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/arr_look.bend as Al
import ./plain_arr_room.bend as Ar0
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../../Compiler/Runtime/proofs/arr_mem.bend as Am
import ../../../../../Compiler/Runtime/proofs/arr_room.bend as Ar
import ../../../../../Compiler/Runtime/proofs/arr_state.bend as As
import ../../../../../Compiler/Runtime/proofs/arr_fill.bend as Af
import ../../../../../Compiler/Runtime/proofs/gc_steps.bend as Ss
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/arr_take.bend as Ak

def Next.run(+own9: Ow.Own, +k: Nat, +b: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.tidy.next()}, [Nt.Wd.adr{b}], s, fs)

def next.blk(+own9: Ow.Own, s: Nt.State, +q: Nat, +b: Nat, +t: A.Sh, +n: Nat, +p: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Next.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +i0: A.Is(Nt.Flat.ws(f), b, Nt.Wd.num{p}), +i1: A.Is(Nt.Flat.ws(f), 1n+b, Nt.Wd.num{n}), +i2: A.Is(Nt.Flat.ws(f), 2n+b, A.Sh.wd(t, b)), +some: Sp.Le(2n, p), +rz: Sp.Le(A.Sh.r(t), A.Block.size(A.Sh.r(t), n)), +hi: Sp.Le(Nat.add(A.Block.size(A.Sh.r(t), n), b), A.Flat.end(f))) ->
  {Next.run(own9, 1n+q, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{Nat.add(A.Block.size(A.Sh.r(t), n), b)}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +r = A.Sh.r(t)
      +z = A.Block.size(r, n)
      +end = A.Flat.end(f)
      +wb = {Nt.Wd.adr{b} : Nt.Wd}
      +hz = {hi : Sp.Le(Nat.add(3n+Nat.mul(n, r), b), end)}
      +in2 = {L.le.skip(3n, Nat.mul(n, r), b, end, hz) : Sp.Le(3n+b, end)}
      +in1 = {K.le.trans(2n+b, 3n+b, end, L.le.up(1n, 2n+b), in2) : Sp.Le(2n+b, end)}
      +in0 = {K.le.trans(1n+b, 2n+b, end, L.le.up(1n, 1n+b), in1) : Sp.Le(1n+b, end)}
      +zz = {K.le.trans(z, Nat.add(z, b), end, K.le.add(z, b), hi) : Sp.Le(z, end)}
      +fr = {Ft.below(r, end, c, K.le.trans(r, z, end, rz, zz)) : {Nt.Nat.fits(r) == True{} : Bool}}
      +fz = {Ft.below(z, end, c, zz) : {Nt.Nat.fits(z) == True{} : Bool}}
      +tw = A.Sh.wd(t, b)
      +er = Nt.Op.run(Nt.Op.size{}, Nt.Wd.none{}, tw)
      D0.fun.run(own9, Rt.Fun.tidy.next(), q, [wb], s0, fs, Nt.Res.ret{Nt.Wd.adr{Nat.add(z, b)}, s0}, found, {==},
        (Nt.Wd.num{p}, (Ao.fetch(s0, f, Some{wb}, b, Nt.Wd.num{p}, hf, {==}, in0, i0), (Nt.Wd.num{n}, (Ao.fetch(s0, f, Nt.Op.run(Nt.Op.plus{}, wb, Nt.Wd.num{1n}), 1n+b, Nt.Wd.num{n}, hf, Ao.plus(b, 1n, 1n+b, {==}, Ft.below(1n+b, end, c, in0)), in1, i1),
          Inr{(O.less.no(p, 2n, some), (tw, (Ao.fetch(s0, f, Nt.Op.run(Nt.Op.plus{}, wb, Nt.Wd.num{2n}), 2n+b, tw, hf, Ao.plus(b, 2n, 2n+b, {==}, Ft.below(2n+b, end, c, in1)), in2, i2),
            (Nt.Wd.adr{Nat.add(z, b)}, (Ao.op.at(Nt.Op.plus{}, Some{wb}, Ase.Size.exp(er, Some{Nt.Wd.num{n}}), wb, Nt.Wd.num{z}, Some{Nt.Wd.adr{Nat.add(z, b)}}, {==}, Ase.size.exp(er, Some{Nt.Wd.num{n}}, r, n, Ag.sh.size(t, b, fr), {==}, fz), Ao.plus(b, z, Nat.add(z, b), {==}, Ft.below(Nat.add(z, b), end, c, hi))), {==})))))})))), {==})

def next.size(+own9: Ow.Own, s: Nt.State, +q: Nat, +b: Nat, +v: Nat, +z: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Next.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +i0: A.Is(Nt.Flat.ws(f), b, Nt.Wd.num{v}), +i1: A.Is(Nt.Flat.ws(f), 1n+b, Nt.Wd.num{z}), +small: Sp.Le(1n+v, 2n), +two: Sp.Le(2n, z), +hi: Sp.Le(Nat.add(z, b), A.Flat.end(f))) ->
  {Next.run(own9, 1n+q, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{Nat.add(z, b)}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +end = A.Flat.end(f)
      +wb = {Nt.Wd.adr{b} : Nt.Wd}
      +in1 = {L.lin([b, end, z], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.C{2n}, L.V{2n}}, L.F{L.P{L.V{2n}, L.V{0n}}, L.V{1n}}], (two, (hi, Unit{})), {==}) : Sp.Le(2n+b, end)}
      +in0 = {K.le.trans(1n+b, 2n+b, end, L.le.up(1n, 1n+b), in1) : Sp.Le(1n+b, end)}
      D0.fun.run(own9, Rt.Fun.tidy.next(), q, [wb], s0, fs, Nt.Res.ret{Nt.Wd.adr{Nat.add(z, b)}, s0}, found, {==},
        (Nt.Wd.num{v}, (Ao.fetch(s0, f, Some{wb}, b, Nt.Wd.num{v}, hf, {==}, in0, i0), (Nt.Wd.num{z}, (Ao.fetch(s0, f, Nt.Op.run(Nt.Op.plus{}, wb, Nt.Wd.num{1n}), 1n+b, Nt.Wd.num{z}, hf, Ao.plus(b, 1n, 1n+b, {==}, Ft.below(1n+b, end, c, in0)), in1, i1),
          Inl{(O.less.yes(v, 2n, small), (Nt.Wd.adr{Nat.add(z, b)}, (Ao.plus(b, z, Nat.add(z, b), {==}, Ft.below(Nat.add(z, b), end, c, hi)), {==})))})))), {==})

def next.run(+own9: Ow.Own, +q: Nat, +b: Nat, x: A.Blk, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Next.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), top: Me0.Tops(x, b), h: Al.Block.is(x, b, Nt.Flat.ws(f), A.Flat.end(f))) ->
  {Next.run(own9, 1n+q, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{Nat.add(A.Blk.size(x), b)}, s} : Nt.Res}:
  match x top h:
    case A.Gap{+n} _ Tuple{Tuple{_, Tuple{i0, i1}}, Tuple{_, hi}}:
      next.size(own9, s, q, b, 0n, 2n+n, f, fs, found, hf, c, i0, i1, {==}, K.le.of_zero(n), hi)
    case A.Log{+n, _} _ Tuple{Tuple{_, Tuple{i0, Tuple{i1, _}}}, Tuple{_, hi}}:
      next.size(own9, s, q, b, 1n, 3n+n, f, fs, found, hf, c, i0, i1, {==}, K.le.of_zero(1n+n), hi)
    case A.Blk{+t, +k, +es, +us} some Tuple{Tuple{_, Tuple{i0, Tuple{i1, Tuple{i2, _}}}}, Tuple{_, hi}}:
      next.blk(own9, s, q, b, t, Nt.Flat.size(k), A.Olds.top(us, 2n+b), f, fs, found, hf, c, i0, i1, i2, some, L.lin([A.Sh.r(t), Nat.mul(Nt.Flat.size(k), A.Sh.r(t))], L.V{0n}, L.P{L.C{3n}, L.V{1n}}, [L.F{L.V{0n}, L.V{1n}}], (Ase.row.le(k, A.Sh.r(t)), Unit{}), {==}), hi)

def Find.run(+own9: Ow.Own, +k: Nat, +b: Nat, +e: Nat, +n: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.array.find.gap()}, [Nt.Wd.adr{b}, Nt.Wd.adr{e}, Nt.Wd.num{n}], s, fs)

def find.end(+own9: Ow.Own, s: Nt.State, +q: Nat, +b: Nat, +e: Nat, +n: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +o: Nt.Res, +found: Me0.Find.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +in3: Sp.Le(4n, A.Flat.end(f)), +eq: {b == e : Nat},
  h: {Ar0.High.run(own9, q, n, Me0.Named.s(s, f, 0n, 0n), fs) == o : Nt.Res}) -> {Find.run(own9, 1n+q, b, e, n, s, fs) == o : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +g = Ao.Wrote(f, 2n, Nt.Wd.num{0n})
      +s1 = Ao.With(s0, g)
      D0.fun.run(own9, Rt.Fun.array.find.gap(), q, [Nt.Wd.adr{b}, Nt.Wd.adr{e}, Nt.Wd.num{n}], s0, fs, o, Me0.find.code(fs, found), {==},
        Inl{(O.some(Bool, Nat.is_eq(b, e), True{}, (%eq : {Nat.is_eq(b, _) == True{} : Bool}; K.eq.refl(b))), (Nt.Wd.num{0n}, (s1, ({==}, (Ao.store(s0, f, Some{Nt.Wd.adr{2n}}, 2n, Nt.Wd.num{0n}, hf, {==}, K.le.trans(3n, 4n, A.Flat.end(f), {==}, in3)),
          (Nt.Wd.num{0n}, (Me0.Named.s(s0, f, 0n, 0n), ({==}, (Ao.store(s1, g, Some{Nt.Wd.adr{3n}}, 3n, Nt.Wd.num{0n}, Ao.flat.with(s0, g), {==}, in3), ([Nt.Wd.num{n}], ({==}, h)))))))))))}, {==})

def find.blk(+own9: Ow.Own, s: Nt.State, +q: Nat, +b: Nat, +b2: Nat, +e: Nat, +n: Nat, +p: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +o: Nt.Res, +found: Me0.Find.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +lt: Sp.Le(1n+b, e), +inb: Sp.Le(1n+b, A.Flat.end(f)),
  +i0: A.Is(Nt.Flat.ws(f), b, Nt.Wd.num{p}), +some: Sp.Le(1n, p), +nx: {Next.run(own9, q, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{b2}, s} : Nt.Res}, h: {Find.run(own9, q, b2, e, n, s, fs) == o : Nt.Res}) -> {Find.run(own9, 1n+q, b, e, n, s, fs) == o : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      D0.fun.run(own9, Rt.Fun.array.find.gap(), q, [Nt.Wd.adr{b}, Nt.Wd.adr{e}, Nt.Wd.num{n}], s0, fs, o, Me0.find.code(fs, found), {==},
        Inr{(Me0.not.end(b, e, lt), (Nt.Wd.num{p}, (Ao.fetch(s0, f, Some{Nt.Wd.adr{b}}, b, Nt.Wd.num{p}, hf, {==}, inb, i0), Inr{(O.some(Bool, Nat.is_eq(p, 0n), False{}, M.ne.gt(p, 0n, some)),
          ([Nt.Wd.adr{b}], (Nt.Wd.adr{b2}, (s0, ({==}, (nx, ([Nt.Wd.adr{b2}, Nt.Wd.adr{e}, Nt.Wd.num{n}], ({==}, h))))))))})))}, {==})

def find.small(+own9: Ow.Own, s: Nt.State, +q: Nat, +b: Nat, +b2: Nat, +e: Nat, +n: Nat, +g: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +o: Nt.Res, +found: Me0.Find.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +lt: Sp.Le(1n+b, e), +inb: Sp.Le(2n+b, A.Flat.end(f)), +fn: {Nt.Nat.fits(2n+n) == True{} : Bool},
  +i0: A.Is(Nt.Flat.ws(f), b, Nt.Wd.num{0n}), +i1: A.Is(Nt.Flat.ws(f), 1n+b, Nt.Wd.num{2n+g}), +small: Sp.Le(1n+g, n), +nx: {Next.run(own9, q, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{b2}, s} : Nt.Res}, h: {Find.run(own9, q, b2, e, n, s, fs) == o : Nt.Res}) -> {Find.run(own9, 1n+q, b, e, n, s, fs) == o : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +wb = {Nt.Wd.adr{b} : Nt.Wd}
      D0.fun.run(own9, Rt.Fun.array.find.gap(), q, [wb, Nt.Wd.adr{e}, Nt.Wd.num{n}], s0, fs, o, Me0.find.code(fs, found), {==},
        Inr{(Me0.not.end(b, e, lt), (Nt.Wd.num{0n}, (Ao.fetch(s0, f, Some{wb}, b, Nt.Wd.num{0n}, hf, {==}, K.le.trans(1n+b, 2n+b, A.Flat.end(f), L.le.up(1n, 1n+b), inb), i0), Inl{({==},
          (Nt.Wd.num{2n+g}, (Ao.fetch(s0, f, Nt.Op.run(Nt.Op.plus{}, wb, Nt.Wd.num{1n}), 1n+b, Nt.Wd.num{2n+g}, hf, Ao.plus(b, 1n, 1n+b, {==}, Ft.below(1n+b, A.Flat.end(f), c, K.le.trans(1n+b, 2n+b, A.Flat.end(f), L.le.up(1n, 1n+b), inb))), inb, i1),
            Inl{(Me0.gap.lt(2n+g, n, True{}, fn, O.less.yes(2n+g, 2n+n, small)), ([wb], (Nt.Wd.adr{b2}, (s0, ({==}, (nx, ([Nt.Wd.adr{b2}, Nt.Wd.adr{e}, Nt.Wd.num{n}], ({==}, h))))))))})))})))}, {==})

def find.here(+own9: Ow.Own, s: Nt.State, +q: Nat, +b: Nat, +e: Nat, +n: Nat, +g: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Find.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +lt: Sp.Le(1n+b, e), +hi: Sp.Le(2n+Nat.add(g, b), A.Flat.end(f)), +low: Sp.Le(8n, b), +fn: {Nt.Nat.fits(2n+n) == True{} : Bool},
  +i0: A.Is(Nt.Flat.ws(f), b, Nt.Wd.num{0n}), +i1: A.Is(Nt.Flat.ws(f), 1n+b, Nt.Wd.num{2n+g}), +big: Sp.Le(n, g)) -> {Find.run(own9, 1n+q, b, e, n, s, fs) == Nt.Res.ret{Nt.Wd.num{b}, Me0.Named.s(s, f, b, 2n+Nat.add(g, b))} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +end = A.Flat.end(f)
      +wb = {Nt.Wd.adr{b} : Nt.Wd}
      +y = {2n+Nat.add(g, b) : Nat}
      +inb = {L.le.skip(2n, g, b, end, hi) : Sp.Le(2n+b, end)}
      +in0 = {K.le.trans(1n+b, 2n+b, end, L.le.up(1n, 1n+b), inb) : Sp.Le(1n+b, end)}
      +in3 = {K.le.trans(4n, 8n, end, {==}, K.le.trans(8n, b, end, low, K.le.trans(b, 1n+b, end, L.le.up(1n, b), in0))) : Sp.Le(4n, end)}
      +nb = {Ao.num.adr(b, Ft.below(b, end, c, K.le.trans(b, 1n+b, end, L.le.up(1n, b), in0))) : {Nt.Op.run(Nt.Op.span{}, wb, Nt.Wd.adr{0n}) == Some{Nt.Wd.num{b}} : Maybe<&2, Nt.Wd>}}
      +f1 = Ao.Wrote(f, 2n, Nt.Wd.num{b})
      +s1 = Ao.With(s0, f1)
      D0.fun.run(own9, Rt.Fun.array.find.gap(), q, [wb, Nt.Wd.adr{e}, Nt.Wd.num{n}], s0, fs, Nt.Res.ret{Nt.Wd.num{b}, Me0.Named.s(s0, f, b, y)}, Me0.find.code(fs, found), {==},
        Inr{(Me0.not.end(b, e, lt), (Nt.Wd.num{0n}, (Ao.fetch(s0, f, Some{wb}, b, Nt.Wd.num{0n}, hf, {==}, in0, i0), Inl{({==},
          (Nt.Wd.num{2n+g}, (Ao.fetch(s0, f, Nt.Op.run(Nt.Op.plus{}, wb, Nt.Wd.num{1n}), 1n+b, Nt.Wd.num{2n+g}, hf, Ao.plus(b, 1n, 1n+b, {==}, Ft.below(1n+b, end, c, in0)), inb, i1),
            Inr{(Me0.gap.lt(2n+g, n, False{}, fn, O.less.no(2n+g, 2n+n, big)), (Nt.Wd.num{b}, (s1, (nb, (Ao.store(s0, f, Some{Nt.Wd.adr{2n}}, 2n, Nt.Wd.num{b}, hf, {==}, K.le.trans(3n, 4n, end, {==}, in3)),
              (Nt.Wd.num{y}, (Me0.Named.s(s0, f, b, y), (Ao.op.at(Nt.Op.add{}, Nt.Op.run(Nt.Op.span{}, wb, Nt.Wd.adr{0n}), Some{Nt.Wd.num{2n+g}}, Nt.Wd.num{b}, Nt.Wd.num{2n+g}, Some{Nt.Wd.num{y}}, nb, {==}, Ao.add(b, 2n+g, y, {==}, Ft.below(y, end, c, hi))),
                (Ao.store(s1, f1, Some{Nt.Wd.adr{3n}}, 3n, Nt.Wd.num{y}, Ao.flat.with(s0, f1), {==}, in3), (Nt.Wd.num{b}, (nb, {==})))))))))))})))})))}, {==})

def next.at(+own9: Ow.Own, q: Nat, +b: Nat, +x: A.Blk, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Next.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +some: Sp.Le(1n, q), top: Me0.Tops(x, b), h: Al.Block.is(x, b, Nt.Flat.ws(f), A.Flat.end(f))) ->
  {Next.run(own9, q, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{Nat.add(A.Blk.size(x), b)}, s} : Nt.Res}:
  match q:
    case 0n:
      K.ff({Next.run(own9, 0n, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{Nat.add(A.Blk.size(x), b)}, s} : Nt.Res}, some)
    case 1n+(+p):
      next.run(own9, p, b, x, s, f, fs, found, hf, c, top, h)

def Find.less(+own9: Ow.Own, +q: Nat, +ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>) -> Type:
  @+b: Nat -> Me0.Bound(ds, b) -> Sp.Le(2n+Nat.add(max, A.Dir.end(ds)), Nat.add(Nat.add(q, b), Nt.Flat.pages(f))) -> Me0.Roomed(ds, max, n, s, Find.run(own9, q, b, A.Dir.end(ds), n, s, fs))

def find.last(+own9: Ow.Own, +q: Nat, +b: Nat, +ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Find.found(fs), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +ask: Sp.Le(n, U32.to_nat(Sp.Ask.most())), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hm: {Sp.State.max(s) == max : Nat},
  +flat: A.Flat.is(f, ds, max), +steps: Sp.Le(2n+Nat.add(max, A.Dir.end(ds)), Nat.add(Nat.add(1n+q, b), Nt.Flat.pages(f))), +e: {A.Dir.end(ds) == b : Nat}) -> Me0.Roomed(ds, max, n, s, Find.run(own9, 1n+q, b, A.Dir.end(ds), n, s, fs)):
  +end = A.Dir.end(ds)
  +t = Me0.Named.s(s, f, 0n, 0n)
  +g = Me0.Named(f, 0n, 0n)
  +g1 = Ao.Wrote(f, 2n, Nt.Wd.num{0n})
  +ws = Nt.Flat.ws(f)
  +p = Nt.Flat.pages(f)
  +in3 = {K.le.trans(4n, 8n, A.Flat.end(f), {==}, K.le.trans(8n, end, A.Flat.end(f), Am.end.low(ds), Ar.flat.end(f, ds, max, flat))) : Sp.Le(4n, A.Flat.end(f))}
  Me0.roomed.of(ds, max, n, s, t, Ar0.High.run(own9, q, n, t, fs), Find.run(own9, 1n+q, b, end, n, s, fs), Me0.named.moves(s, f, 0n, 0n),
    Me0.high.roomed(ds, max, n, t, Ar0.High.run(own9, q, n, t, fs), Ar0.high.run(own9, q, n, ds, max, fs, Me0.find.high(fs, found), most, ask, t, g, Ao.flat.with(Ao.With(s, g1), g), Ar.with.max(Ao.With(s, g1), g, max, Ar.with.max(s, g1, max, hm)),
      Me0.named.is(f, ds, max, 0n, 0n, Inl{(Me0.named.two(ws, 0n, 0n), Am.sets.same(Nt.Flat.sets(ws, 2n, Nt.Wd.num{0n}), 3n, Nt.Wd.num{0n}))}, flat),
      L.lin([max, end, q, b, p], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{2n}, L.V{4n}}, [L.F{L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.P{L.C{1n}, L.V{2n}}, L.V{3n}}, L.V{4n}}}, L.F{L.V{3n}, L.V{1n}}], (steps, (L.eq.le(b, end, e), Unit{})), {==}))),
    +x => h => find.end(own9, s, q, b, end, n, f, fs, x, found, hf, in3, Equal.sym(Nat, end, b, e), h))

def find.pass(+own9: Ow.Own, +q: Nat, +b: Nat, +b2: Nat, +z: Nat, +ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +steps: Sp.Le(2n+Nat.add(max, A.Dir.end(ds)), Nat.add(Nat.add(1n+q, b), Nt.Flat.pages(f))), +z2: Sp.Le(2n, z), +e: {Nat.add(z, b) == b2 : Nat}, bd: Me0.Bound(ds, b2), ih: Find.less(own9, q, ds, max, n, s, f, fs),
  g: @+x: Nt.Res -> {Find.run(own9, q, b2, A.Dir.end(ds), n, s, fs) == x : Nt.Res} -> {Find.run(own9, 1n+q, b, A.Dir.end(ds), n, s, fs) == x : Nt.Res}) -> Me0.Roomed(ds, max, n, s, Find.run(own9, 1n+q, b, A.Dir.end(ds), n, s, fs)):
  +end = A.Dir.end(ds)
  +p = Nt.Flat.pages(f)
  Me0.roomed.of(ds, max, n, s, s, Find.run(own9, q, b2, end, n, s, fs), Find.run(own9, 1n+q, b, end, n, s, fs), As.moves.refl(s),
    ih(b2, bd, L.lin([max, end, q, b, p, z, b2], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.V{2n}, L.V{6n}}, L.V{4n}}, [L.F{L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.P{L.C{1n}, L.V{2n}}, L.V{3n}}, L.V{4n}}}, L.F{L.C{2n}, L.V{5n}}, L.F{L.P{L.V{5n}, L.V{3n}}, L.V{6n}}], (steps, (z2, (L.le.eq(Nat.add(z, b), b2, e), Unit{}))), {==})), g)

def find.gap(+own9: Ow.Own, +q: Nat, +b: Nat, +ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Find.found(fs), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +fn: {Nt.Nat.fits(2n+n) == True{} : Bool}, +hf: {Nt.State.flat(s) == f : Nt.Wd},
  +flat: A.Flat.is(f, ds, max), +steps: Sp.Le(2n+Nat.add(max, A.Dir.end(ds)), Nat.add(Nat.add(1n+q, b), Nt.Flat.pages(f))), +some: Sp.Le(1n, q), +lt: Sp.Le(1n+b, A.Dir.end(ds)), ih: Find.less(own9, q, ds, max, n, s, f, fs),
  +g: Nat, +has: A.Dir.has(ds, b, A.Gap{g}), bd: Me0.Bound(ds, Nat.add(2n+g, b)), isb: Al.Block.is(A.Gap{g}, b, Nt.Flat.ws(f), A.Flat.end(f)), cmp: Sp.Alt(Sp.Le(n, g), Sp.Le(1n+g, n))) -> Me0.Roomed(ds, max, n, s, Find.run(own9, 1n+q, b, A.Dir.end(ds), n, s, fs)):
  match isb cmp:
    case Tuple{Tuple{_, Tuple{i0, i1}}, Tuple{low, hi0}} Inl{+big}:
      +y = {2n+Nat.add(g, b) : Nat}
      +hi = {hi0 : Sp.Le(2n+Nat.add(g, b), A.Flat.end(f))}
      +t = Me0.Named.s(s, f, b, y)
      +g1 = Ao.Wrote(f, 2n, Nt.Wd.num{b})
      +nf = Me0.Named(f, b, y)
      +ws = Nt.Flat.ws(f)
      +ht = {Ao.flat.with(Ao.With(s, g1), nf) : {Nt.State.flat(t) == nf : Nt.Wd}}
      +e2 = Equal.sym(Nt.Wd, Nt.State.flat(t), nf, ht)
      +i2 = {Me0.named.two(ws, b, y) : A.Is(Nt.Flat.ws(nf), 2n, Nt.Wd.num{b})}
      +i3 = {Am.sets.same(Nt.Flat.sets(ws, 2n, Nt.Wd.num{b}), 3n, Nt.Wd.num{y}) : A.Is(Nt.Flat.ws(nf), 3n, Nt.Wd.num{y})}
      +d = Nat.sub(g, n)
      +eg = {Ss.gap(n, g, big) : {Nat.add(d, n) == g : Nat}}
      +ge = Equal.sym(Nat, Nat.add(d, n), g, eg)
      (Nt.Wd.num{b}, (t, (find.here(own9, s, q, b, A.Dir.end(ds), n, g, f, fs, found, hf, c, lt, hi, low, fn, i0, i1, big), (Me0.named.moves(s, f, b, y),
        ((%e2 : A.Flat.is(_, ds, max); Me0.named.is(f, ds, max, b, y, Inr{(b, (g, (has, (i2, i3))))}, flat)),
          Inr{(b, ({==}, ((%e2 : Af.Place(ds, Nt.Flat.ws(_), n, b); Inr{(d, ((%ge : A.Dir.has(ds, b, A.Gap{_}); has), (i2, (%ge : A.Is(Nt.Flat.ws(nf), 3n, Nt.Wd.num{2n+Nat.add(_, b)}); i3))))}),
            (%e2 : Sp.Le(Nat.add(n, b), A.Flat.end(_)); L.lin([n, b, g, A.Flat.end(f)], L.P{L.V{0n}, L.V{1n}}, L.V{3n}, [L.F{L.V{0n}, L.V{2n}}, L.F{L.P{L.C{2n}, L.P{L.V{2n}, L.V{1n}}}, L.V{3n}}], (big, (hi, Unit{})), {==})))))})))))
    case Tuple{Tuple{fine, Tuple{+i0, j1}}, Tuple{+low, hi0}} Inr{+small}:
      +y = {2n+Nat.add(g, b) : Nat}
      +i1 = {j1 : A.Is(Nt.Flat.ws(f), 1n+b, Nt.Wd.num{2n+g})}
      +hi = {hi0 : Sp.Le(2n+Nat.add(g, b), A.Flat.end(f))}
      +end = A.Flat.end(f)
      find.pass(own9, q, b, y, 2n+g, ds, max, n, s, f, fs, steps, K.le.of_zero(g), {==}, bd, ih, +o => h =>
        find.small(own9, s, q, b, y, A.Dir.end(ds), n, g, f, fs, o, found, hf, c, lt, L.le.skip(2n, g, b, end, hi), fn, i0, i1, small,
          next.at(own9, q, b, A.Gap{g}, s, f, fs, Me0.find.next(fs, found), hf, c, some, Unit{}, ((Unit{}, (i0, i1)), (low, hi))), h))

def find.at(+own9: Ow.Own, +q: Nat, +b: Nat, +ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Find.found(fs), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +fn: {Nt.Nat.fits(2n+n) == True{} : Bool}, +hf: {Nt.State.flat(s) == f : Nt.Wd},
  +flat: A.Flat.is(f, ds, max), +steps: Sp.Le(2n+Nat.add(max, A.Dir.end(ds)), Nat.add(Nat.add(1n+q, b), Nt.Flat.pages(f))), +some: Sp.Le(1n, q), +lt: Sp.Le(1n+b, A.Dir.end(ds)), ih: Find.less(own9, q, ds, max, n, s, f, fs),
  x: A.Blk, +has: A.Dir.has(ds, b, x), +top: Me0.Tops(x, b), bd: Me0.Bound(ds, Nat.add(A.Blk.size(x), b)), +isb: Al.Block.is(x, b, Nt.Flat.ws(f), A.Flat.end(f)), cmp: @+g: Nat -> Sp.Alt(Sp.Le(n, g), Sp.Le(1n+g, n))) -> Me0.Roomed(ds, max, n, s, Find.run(own9, 1n+q, b, A.Dir.end(ds), n, s, fs)):
  match x top isb:
    case A.Blk{+t, +k, +es, +us} +top0 Tuple{Tuple{fine, Tuple{i0, more}}, Tuple{low, hi0}}:
      +y = {A.Blk{t, k, es, us} : A.Blk}
      +end = A.Flat.end(f)
      +p = A.Olds.top(us, 2n+b)
      +hi = {hi0 : Sp.Le(Nat.add(A.Blk.size(y), b), end)}
      +inb = {K.le.trans(1n+b, A.Dir.end(ds), end, lt, Ar.flat.end(f, ds, max, flat)) : Sp.Le(1n+b, end)}
      find.pass(own9, q, b, Nat.add(A.Blk.size(y), b), A.Blk.size(y), ds, max, n, s, f, fs, steps, Me0.size.two(y), {==}, bd, ih, +o => h =>
        find.blk(own9, s, q, b, Nat.add(A.Blk.size(y), b), A.Dir.end(ds), n, p, f, fs, o, found, hf, lt, inb, i0, K.le.trans(1n, 2n, p, {==}, top0),
          next.at(own9, q, b, y, s, f, fs, Me0.find.next(fs, found), hf, c, some, top0, ((fine, (i0, more)), (low, hi))), h))
    case A.Log{+m, +vs} _ Tuple{Tuple{fine, Tuple{i0, more}}, Tuple{low, hi0}}:
      +y = {A.Log{m, vs} : A.Blk}
      +end = A.Flat.end(f)
      +hi = {hi0 : Sp.Le(Nat.add(A.Blk.size(y), b), end)}
      +inb = {K.le.trans(1n+b, A.Dir.end(ds), end, lt, Ar.flat.end(f, ds, max, flat)) : Sp.Le(1n+b, end)}
      find.pass(own9, q, b, Nat.add(A.Blk.size(y), b), A.Blk.size(y), ds, max, n, s, f, fs, steps, Me0.size.two(y), {==}, bd, ih, +o => h =>
        find.blk(own9, s, q, b, Nat.add(A.Blk.size(y), b), A.Dir.end(ds), n, 1n, f, fs, o, found, hf, lt, inb, i0, {==},
          next.at(own9, q, b, y, s, f, fs, Me0.find.next(fs, found), hf, c, some, Unit{}, ((fine, (i0, more)), (low, hi))), h))
    case A.Gap{+g} _ Tuple{Tuple{fine, Tuple{i0, i1}}, Tuple{low, hi0}}:
      find.gap(own9, q, b, ds, max, n, s, f, fs, found, c, fn, hf, flat, steps, some, lt, ih, g, has, bd, ((fine, (i0, i1)), (low, hi0)), cmp(g))

def find.go(+own9: Ow.Own, +q: Nat, +b: Nat, +ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Find.found(fs), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +ask: Sp.Le(n, U32.to_nat(Sp.Ask.most())), +fn: {Nt.Nat.fits(2n+n) == True{} : Bool}, +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hm: {Sp.State.max(s) == max : Nat},
  +flat: A.Flat.is(f, ds, max), +steps: Sp.Le(2n+Nat.add(max, A.Dir.end(ds)), Nat.add(Nat.add(1n+q, b), Nt.Flat.pages(f))), ih: Find.less(own9, q, ds, max, n, s, f, fs), h: Me0.Nexts(ds, b)) -> Me0.Roomed(ds, max, n, s, Find.run(own9, 1n+q, b, A.Dir.end(ds), n, s, fs)):
  match h:
    case Inl{e}:
      find.last(own9, q, b, ds, max, n, s, f, fs, found, most, ask, hf, hm, flat, steps, e)
    case Inr{Tuple{+x, Tuple{+has, bd}}}:
      +end = A.Dir.end(ds)
      +p = Nt.Flat.pages(f)
      +z = A.Blk.size(x)
      +up = {Al.has.low(ds, b, x, has) : Sp.Le(Nat.add(z, b), end)}
      +zt = {Me0.size.two(x) : Sp.Le(2n, z)}
      find.at(own9, q, b, ds, max, n, s, f, fs, found, As.flat.cap(f, ds, max, most, flat), fn, hf, flat, steps,
        L.lin([max, end, q, b, p, z], L.C{1n}, L.V{2n}, [L.F{L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.P{L.C{1n}, L.V{2n}}, L.V{3n}}, L.V{4n}}}, L.F{L.P{L.V{5n}, L.V{3n}}, L.V{1n}}, L.F{L.C{2n}, L.V{5n}}, L.F{L.V{4n}, L.V{0n}}], (steps, (up, (zt, (Ar.flat.max(f, ds, max, flat), Unit{})))), {==}),
        L.lin([b, end, z], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.V{2n}, L.V{0n}}, L.V{1n}}, L.F{L.C{2n}, L.V{2n}}], (up, (zt, Unit{})), {==}), ih, x, has, Me0.dir.tops(ds, f, b, x, has, Ag.flat.reads(ds, f, max, As.flat.cap(f, ds, max, most, flat), flat)), bd, Ag.dir.is(ds, f, max, b, x, flat, has), +g => M.le.or(n, g))

def find.run(+own9: Ow.Own, k: Nat, +b: Nat, +ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Find.found(fs), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +ask: Sp.Le(n, U32.to_nat(Sp.Ask.most())), +fn: {Nt.Nat.fits(2n+n) == True{} : Bool}, +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hm: {Sp.State.max(s) == max : Nat},
  +flat: A.Flat.is(f, ds, max), +bd: Me0.Bound(ds, b), +steps: Sp.Le(2n+Nat.add(max, A.Dir.end(ds)), Nat.add(Nat.add(k, b), Nt.Flat.pages(f)))) -> Me0.Roomed(ds, max, n, s, Find.run(own9, k, b, A.Dir.end(ds), n, s, fs)):
  match k:
    case 0n:
      K.ff(Me0.Roomed(ds, max, n, s, Find.run(own9, 0n, b, A.Dir.end(ds), n, s, fs)), L.lin([max, A.Dir.end(ds), b, Nt.Flat.pages(f)], L.C{1n}, L.C{0n}, [L.F{L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.V{2n}, L.V{3n}}}, L.F{L.V{2n}, L.V{1n}}, L.F{L.V{3n}, L.V{0n}}], (steps, (Me0.bound.high(ds, b, bd), (Ar.flat.max(f, ds, max, flat), Unit{}))), {==}))
    case 1n+(+q):
      find.go(own9, q, b, ds, max, n, s, f, fs, found, most, ask, fn, hf, hm, flat, steps, +b2 => bd2 => st => find.run(own9, q, b2, ds, max, n, s, f, fs, found, most, ask, fn, hf, hm, flat, bd2, st), Me0.bound.next(ds, b, bd))

def Room.run(+own9: Ow.Own, +k: Nat, +n: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.array.room()}, [Nt.Wd.num{n}], s, fs)

def room.none(+own9: Ow.Own, s: Nt.State, +q: Nat, +n: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +o: Nt.Res, +found: Me0.Room.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +in3: Sp.Le(4n, A.Flat.end(f)), +fn: {Nt.Nat.fits(2n+n) == True{} : Bool},
  +i2: A.Is(Nt.Flat.ws(f), 2n, Nt.Wd.num{0n}), +i3: A.Is(Nt.Flat.ws(f), 3n, Nt.Wd.num{0n}), h: {Ar0.High.run(own9, q, n, s, fs) == o : Nt.Res}) -> {Room.run(own9, 1n+q, n, s, fs) == o : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +e0 = {Equal.cong(Nat, Bool, z => Nt.Nat.fits(2n+z), n, Nat.add(n, 0n), Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n))) : {Nt.Nat.fits(2n+n) == Nt.Nat.fits(2n+Nat.add(n, 0n)) : Bool}}
      D0.fun.run(own9, Rt.Fun.array.room(), q, [Nt.Wd.num{n}], s0, fs, o, Me0.room.code(fs, found), {==},
        (Nt.Wd.num{0n}, (Ao.fetch(s0, f, Some{Nt.Wd.adr{3n}}, 3n, Nt.Wd.num{0n}, hf, {==}, in3, i3), (Nt.Wd.num{0n}, (Ao.fetch(s0, f, Some{Nt.Wd.adr{2n}}, 2n, Nt.Wd.num{0n}, hf, {==}, K.le.trans(3n, 4n, A.Flat.end(f), {==}, in3), i2),
          Inl{(Me0.room.lt(0n, 0n, n, True{}, fn, Equal.trans(Bool, Nt.Nat.fits(2n+Nat.add(n, 0n)), Nt.Nat.fits(2n+n), True{}, Equal.sym(Bool, Nt.Nat.fits(2n+n), Nt.Nat.fits(2n+Nat.add(n, 0n)), e0), fn), O.less.yes(0n, 2n+Nat.add(n, 0n), {==})),
            Inl{({==}, ([Nt.Wd.num{n}], ({==}, h)))})})))), {==})

def room.here(+own9: Ow.Own, s: Nt.State, +q: Nat, +n: Nat, +b: Nat, +e: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Room.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +in3: Sp.Le(4n, A.Flat.end(f)), +fn: {Nt.Nat.fits(2n+n) == True{} : Bool}, +fx: {Nt.Nat.fits(2n+Nat.add(n, b)) == True{} : Bool},
  +i2: A.Is(Nt.Flat.ws(f), 2n, Nt.Wd.num{b}), +i3: A.Is(Nt.Flat.ws(f), 3n, Nt.Wd.num{e}), +big: Sp.Le(2n+Nat.add(n, b), e)) -> {Room.run(own9, 1n+q, n, s, fs) == Nt.Res.ret{Nt.Wd.num{b}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      D0.fun.run(own9, Rt.Fun.array.room(), q, [Nt.Wd.num{n}], s0, fs, Nt.Res.ret{Nt.Wd.num{b}, s0}, Me0.room.code(fs, found), {==},
        (Nt.Wd.num{e}, (Ao.fetch(s0, f, Some{Nt.Wd.adr{3n}}, 3n, Nt.Wd.num{e}, hf, {==}, in3, i3), (Nt.Wd.num{b}, (Ao.fetch(s0, f, Some{Nt.Wd.adr{2n}}, 2n, Nt.Wd.num{b}, hf, {==}, K.le.trans(3n, 4n, A.Flat.end(f), {==}, in3), i2),
          Inr{(Me0.room.lt(e, b, n, False{}, fn, fx, O.less.no(e, 2n+Nat.add(n, b), big)), (Nt.Wd.num{b}, ({==}, {==})))})))), {==})

def args.two(+own9: Ow.Own, s: Nt.State, +a: Nt.Exp, +b: Nt.Exp, +c: Nt.Exp, +ls: List<&2, Nt.Wd>, +x: Nt.Wd, +y: Nt.Wd, +z: Nt.Wd, ha: {Gv9.State.exp(own9, s, a, ls) == Some{x} : Maybe<&2, Nt.Wd>}, hb: {Gv9.State.exp(own9, s, b, ls) == Some{y} : Maybe<&2, Nt.Wd>}, hc: {Gv9.State.exp(own9, s, c, ls) == Some{z} : Maybe<&2, Nt.Wd>}) ->
  {Gv9.State.exps(own9, s, [a, b, c], ls) == Some{[x, y, z]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match s:
    case Nt.State{+m, +gs, +pages, _, _}:
      +ec = Gv9.Exp.run(own9, c, ls, m, gs, pages)
      +eb = Gv9.Exp.run(own9, b, ls, m, gs, pages)
      Ao.cons(Gv9.Exp.run(own9, a, ls, m, gs, pages), x, Nt.Wds.cons(eb, Nt.Wds.cons(ec, Some{Nil{}})), [y, z], ha, Ao.cons(eb, y, Nt.Wds.cons(ec, Some{Nil{}}), [z], hb, Ao.cons(ec, z, Some{Nil{}}, Nil{}, hc, {==})))

def room.arm(+own9: Ow.Own, +q: Nat, +n: Nat, +b: Nat, +e: Nat, +v: Nat, +to: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +o: Nt.Res, +hf: {Nt.State.flat(s) == f : Nt.Wd}, +in8: Sp.Le(8n, A.Flat.end(f)), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +fn: {Nt.Nat.fits(2n+n) == True{} : Bool},
  +i0: A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{to}), +inb: Sp.Le(e, A.Flat.end(f)), +ine: Sp.Le(to, A.Flat.end(f)),
  h: Sp.Alt(Sp.And(Sp.Le(1n+v, 2n+n), {Ar0.High.run(own9, q, n, s, fs) == o : Nt.Res}), Sp.And(Sp.Le(2n+n, v), {Find.run(own9, q, e, to, n, s, fs) == o : Nt.Res}))) -> D0.Does(own9, Me0.Room.arms(), q, [Nt.Wd.num{n}, Nt.Wd.num{e}, Nt.Wd.num{b}, Nt.Wd.num{v}], s, fs, o):
  match s h:
    case Nt.State{+m, +gs, +pages, +max, +oks} Inl{Tuple{+lt, h}}:
      Inl{(Me0.gap.lt(v, n, True{}, fn, O.less.yes(v, 2n+n, lt)), ([Nt.Wd.num{n}], ({==}, h)))}
    case Nt.State{+m, +gs, +pages, +max, +oks} Inr{Tuple{+ge, h}}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +end = A.Flat.end(f)
      +pb = Ao.plus(0n, e, e, K.add.zero(e), Ft.below(e, end, c, inb))
      +pe = Ao.plus(0n, to, to, K.add.zero(to), Ft.below(to, end, c, ine))
      Inr{(Me0.gap.lt(v, n, False{}, fn, O.less.no(v, 2n+n, ge)), (Nt.Wd.num{to}, (Ao.fetch(s0, f, Some{Nt.Wd.adr{0n}}, 0n, Nt.Wd.num{to}, hf, {==}, K.le.trans(1n, 8n, end, {==}, in8), i0),
        ([Nt.Wd.adr{e}, Nt.Wd.adr{to}, Nt.Wd.num{n}], (args.two(own9, s0, Rt.Adr(0n, Rt.L(1n)), Rt.Adr(0n, Rt.L(4n)), Rt.L(0n), [Nt.Wd.num{n}, Nt.Wd.num{e}, Nt.Wd.num{b}, Nt.Wd.num{v}, Nt.Wd.num{to}], Nt.Wd.adr{e}, Nt.Wd.adr{to}, Nt.Wd.num{n}, pb, pe, {==}), h)))))}

def room.look(+own9: Ow.Own, s: Nt.State, +q: Nat, +n: Nat, +b: Nat, +e: Nat, +v: Nat, +to: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +o: Nt.Res, +found: Me0.Room.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +in8: Sp.Le(8n, A.Flat.end(f)), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +fn: {Nt.Nat.fits(2n+n) == True{} : Bool}, +fx: {Nt.Nat.fits(2n+Nat.add(n, b)) == True{} : Bool},
  +i0: A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{to}), +i2: A.Is(Nt.Flat.ws(f), 2n, Nt.Wd.num{b}), +i3: A.Is(Nt.Flat.ws(f), 3n, Nt.Wd.num{e}), +i6: A.Is(Nt.Flat.ws(f), 6n, Nt.Wd.num{v}), +low: Sp.Le(1n, b), +inb: Sp.Le(e, A.Flat.end(f)), +ine: Sp.Le(to, A.Flat.end(f)), +small: Sp.Le(1n+e, 2n+Nat.add(n, b)),
  h: Sp.Alt(Sp.And(Sp.Le(1n+v, 2n+n), {Ar0.High.run(own9, q, n, s, fs) == o : Nt.Res}), Sp.And(Sp.Le(2n+n, v), {Find.run(own9, q, e, to, n, s, fs) == o : Nt.Res}))) -> {Room.run(own9, 1n+q, n, s, fs) == o : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +end = A.Flat.end(f)
      D0.fun.run(own9, Rt.Fun.array.room(), q, [Nt.Wd.num{n}], s0, fs, o, Me0.room.code(fs, found), {==},
        (Nt.Wd.num{e}, (Ao.fetch(s0, f, Some{Nt.Wd.adr{3n}}, 3n, Nt.Wd.num{e}, hf, {==}, K.le.trans(4n, 8n, end, {==}, in8), i3), (Nt.Wd.num{b}, (Ao.fetch(s0, f, Some{Nt.Wd.adr{2n}}, 2n, Nt.Wd.num{b}, hf, {==}, K.le.trans(3n, 8n, end, {==}, in8), i2),
          Inl{(Me0.room.lt(e, b, n, True{}, fn, fx, O.less.yes(e, 2n+Nat.add(n, b), small)),
            Inr{(O.some(Bool, Nat.is_eq(b, 0n), False{}, M.ne.gt(b, 0n, low)), (Nt.Wd.num{v}, (Ao.fetch(s0, f, Some{Nt.Wd.adr{6n}}, 6n, Nt.Wd.num{v}, hf, {==}, K.le.trans(7n, 8n, end, {==}, in8), i6),
              room.arm(own9, q, n, b, e, v, to, s0, f, fs, o, hf, in8, c, fn, i0, inb, ine, h))))})})))), {==})

def room.go(+own9: Ow.Own, +q: Nat, +n: Nat, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Room.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +flat: A.Flat.is(f, ds, max), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +fn: {Nt.Nat.fits(2n+n) == True{} : Bool}, +in8: Sp.Le(8n, A.Flat.end(f)), +ask: Sp.Le(n, U32.to_nat(Sp.Ask.most())),
  +i0: A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{A.Dir.end(ds)}), +v: Nat, +i6: A.Is(Nt.Flat.ws(f), 6n, Nt.Wd.num{v}), +b: Nat, +g: Nat, +i2: A.Is(Nt.Flat.ws(f), 2n, Nt.Wd.num{b}), +i3: A.Is(Nt.Flat.ws(f), 3n, Nt.Wd.num{2n+Nat.add(g, b)}), +low: Sp.Le(8n, b), +hi: Sp.Le(2n+Nat.add(g, b), A.Flat.end(f)), +lt: Sp.Le(1n+g, n), +r: Nt.Res,
  goes: @+o: Nt.Res -> {r == o : Nt.Res} -> Sp.Alt(Sp.And(Sp.Le(1n+v, 2n+n), {Ar0.High.run(own9, q, n, s, fs) == o : Nt.Res}), Sp.And(Sp.Le(2n+n, v), {Find.run(own9, q, 2n+Nat.add(g, b), A.Dir.end(ds), n, s, fs) == o : Nt.Res})), h: Me0.Roomed(ds, max, n, s, r)) -> Me0.Roomed(ds, max, n, s, Room.run(own9, 1n+q, n, s, fs)):
  +end = A.Flat.end(f)
  +in2 = {L.le.skip(2n, g, b, end, hi) : Sp.Le(2n+b, end)}
  Me0.roomed.of(ds, max, n, s, s, r, Room.run(own9, 1n+q, n, s, fs), As.moves.refl(s), h, +o => e => room.look(own9, s, q, n, b, 2n+Nat.add(g, b), v, A.Dir.end(ds), f, fs, o, found, hf, in8, c, fn,
    Ft.near(2n+Nat.add(n, b), end, c, Me0.far.sum(n, b, end, U32.to_nat(Sp.Ask.most()), ask, in2)), i0, i2, i3, i6, K.le.trans(1n, 8n, b, {==}, low), hi, Ar.flat.end(f, ds, max, flat),
    L.lin([n, g, b], L.P{L.C{1n}, L.P{L.C{2n}, L.P{L.V{1n}, L.V{2n}}}}, L.P{L.C{2n}, L.P{L.V{0n}, L.V{2n}}}, [L.F{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}], (lt, Unit{}), {==}), goes(o, e)))

def room.in(+own9: Ow.Own, +q: Nat, +n: Nat, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Room.found(fs), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +ask: Sp.Le(n, U32.to_nat(Sp.Ask.most())), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hm: {Sp.State.max(s) == max : Nat},
  +flat: A.Flat.is(f, ds, max), +steps: Sp.Le(Nat.add(max, A.Dir.end(ds)), 1n+q), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +fn: {Nt.Nat.fits(2n+n) == True{} : Bool}, +in8: Sp.Le(8n, A.Flat.end(f)),
  +i0: A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{A.Dir.end(ds)}), +v: Nat, +i6: A.Is(Nt.Flat.ws(f), 6n, Nt.Wd.num{v}), +b: Nat, +g: Nat, +has: A.Dir.has(ds, b, A.Gap{g}), +i2: A.Is(Nt.Flat.ws(f), 2n, Nt.Wd.num{b}), +i3: A.Is(Nt.Flat.ws(f), 3n, Nt.Wd.num{2n+Nat.add(g, b)}),
  +low: Sp.Le(8n, b), +hi: Sp.Le(2n+Nat.add(g, b), A.Flat.end(f)), cmp: Sp.Alt(Sp.Le(n, g), Sp.Le(1n+g, n)), big: Sp.Alt(Sp.Le(2n+n, v), Sp.Le(1n+v, 2n+n))) -> Me0.Roomed(ds, max, n, s, Room.run(own9, 1n+q, n, s, fs)):
  match cmp big:
    case Inl{+le} _:
      +end = A.Flat.end(f)
      +e2 = Equal.sym(Nt.Wd, Nt.State.flat(s), f, hf)
      +y = {2n+Nat.add(g, b) : Nat}
      +d = Nat.sub(g, n)
      +ge = Equal.sym(Nat, Nat.add(d, n), g, Ss.gap(n, g, le))
      +up = {L.lin([n, g, b], L.P{L.C{2n}, L.P{L.V{0n}, L.V{2n}}}, L.P{L.C{2n}, L.P{L.V{1n}, L.V{2n}}}, [L.F{L.V{0n}, L.V{1n}}], (le, Unit{}), {==}) : Sp.Le(2n+Nat.add(n, b), y)}
      +nb = {K.le.trans(Nat.add(n, b), 2n+Nat.add(n, b), end, L.le.up(2n, Nat.add(n, b)), K.le.trans(2n+Nat.add(n, b), y, end, up, hi)) : Sp.Le(Nat.add(n, b), end)}
      (Nt.Wd.num{b}, (s, (room.here(own9, s, q, n, b, y, f, fs, found, hf, K.le.trans(4n, 8n, end, {==}, in8), fn, Ft.below(2n+Nat.add(n, b), end, c, K.le.trans(2n+Nat.add(n, b), y, end, up, hi)), i2, i3, up), (As.moves.refl(s), ((%e2 : A.Flat.is(_, ds, max); flat),
        Inr{(b, ({==}, ((%e2 : Af.Place(ds, Nt.Flat.ws(_), n, b); Inr{(d, ((%ge : A.Dir.has(ds, b, A.Gap{_}); has), (i2, (%ge : A.Is(Nt.Flat.ws(f), 3n, Nt.Wd.num{2n+Nat.add(_, b)}); i3))))}), (%e2 : Sp.Le(Nat.add(n, b), A.Flat.end(_)); nb))))})))))
    case Inr{+lt} Inl{+ge}:
      room.go(own9, q, n, ds, max, s, f, fs, found, hf, flat, c, fn, in8, ask, i0, v, i6, b, g, i2, i3, low, hi, lt, Find.run(own9, q, 2n+Nat.add(g, b), A.Dir.end(ds), n, s, fs), +o => h => Inr{(ge, h)},
        find.run(own9, q, 2n+Nat.add(g, b), ds, max, n, s, f, fs, Me0.room.find(fs, found), most, ask, fn, hf, hm, flat, Me0.has.bound(ds, b, A.Gap{g}, has),
          L.lin([max, A.Dir.end(ds), q, b, Nt.Flat.pages(f), g], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.V{2n}, L.P{L.C{2n}, L.P{L.V{5n}, L.V{3n}}}}, L.V{4n}}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.P{L.C{1n}, L.V{2n}}}, L.F{L.C{8n}, L.V{3n}}], (steps, (low, Unit{})), {==})))
    case Inr{+lt} Inr{+less}:
      room.go(own9, q, n, ds, max, s, f, fs, found, hf, flat, c, fn, in8, ask, i0, v, i6, b, g, i2, i3, low, hi, lt, Ar0.High.run(own9, q, n, s, fs), +o => h => Inl{(less, h)},
        Me0.high.roomed(ds, max, n, s, Ar0.High.run(own9, q, n, s, fs), Ar0.high.run(own9, q, n, ds, max, fs, Me0.find.high(fs, Me0.room.find(fs, found)), most, ask, s, f, hf, hm, flat, Me0.high.steps(max, A.Dir.end(ds), q, Nt.Flat.pages(f), Am.end.low(ds), steps))))

def room.at(+own9: Ow.Own, +q: Nat, +n: Nat, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Room.found(fs), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +ask: Sp.Le(n, U32.to_nat(Sp.Ask.most())), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hm: {Sp.State.max(s) == max : Nat},
  +flat: A.Flat.is(f, ds, max), +steps: Sp.Le(Nat.add(max, A.Dir.end(ds)), 1n+q), +w0: A.Ends.at(ds, Nt.Flat.ws(f)), n6: A.Num.at(Nt.Flat.ws(f), 6n), gap: A.Gap.at(ds, Nt.Flat.ws(f))) -> Me0.Roomed(ds, max, n, s, Room.run(own9, 1n+q, n, s, fs)):
  match n6 gap:
    case _ Inl{Tuple{+i2, i3a}}:
      +i3 = {i3a : A.Is(Nt.Flat.ws(f), 3n, Nt.Wd.num{0n})}
      +c = As.flat.cap(f, ds, max, most, flat)
      +in8 = {K.le.trans(8n, A.Dir.end(ds), A.Flat.end(f), Am.end.low(ds), Ar.flat.end(f, ds, max, flat)) : Sp.Le(8n, A.Flat.end(f))}
      +hr = Ar0.High.run(own9, q, n, s, fs)
      Me0.roomed.of(ds, max, n, s, s, hr, Room.run(own9, 1n+q, n, s, fs), As.moves.refl(s), Me0.high.roomed(ds, max, n, s, hr, Ar0.high.run(own9, q, n, ds, max, fs, Me0.find.high(fs, Me0.room.find(fs, found)), most, ask, s, f, hf, hm, flat, Me0.high.steps(max, A.Dir.end(ds), q, Nt.Flat.pages(f), Am.end.low(ds), steps))),
        +o => h => room.none(own9, s, q, n, f, fs, o, found, hf, K.le.trans(4n, 8n, A.Flat.end(f), {==}, in8), Me0.two.fits(n, A.Flat.end(f), c, ask, in8), i2, i3, h))
    case Tuple{+v, Tuple{+i6, _}} Inr{Tuple{+b, Tuple{+g, Tuple{+has, Tuple{+i2, i3a}}}}}:
      +i3 = {i3a : A.Is(Nt.Flat.ws(f), 3n, Nt.Wd.num{2n+Nat.add(g, b)})}
      +c = As.flat.cap(f, ds, max, most, flat)
      +end = A.Flat.end(f)
      +in8 = {K.le.trans(8n, A.Dir.end(ds), end, Am.end.low(ds), Ar.flat.end(f, ds, max, flat)) : Sp.Le(8n, end)}
      room.in(own9, q, n, ds, max, s, f, fs, found, most, ask, hf, hm, flat, steps, c, Me0.two.fits(n, end, c, ask, in8), in8, Ak.zero.word(ds, Nt.Flat.ws(f), b, A.Gap{g}, has, w0), v, i6, b, g, has, i2, i3,
        Me0.bound.low(ds, b, Me0.has.start(ds, b, A.Gap{g}, has)), K.le.trans(2n+Nat.add(g, b), A.Dir.end(ds), end, Al.has.low(ds, b, A.Gap{g}, has), Ar.flat.end(f, ds, max, flat)), M.le.or(n, g), M.le.or(2n+n, v))

def room.split(+own9: Ow.Own, +q: Nat, +n: Nat, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Room.found(fs), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +ask: Sp.Le(n, U32.to_nat(Sp.Ask.most())), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hm: {Sp.State.max(s) == max : Nat},
  +steps: Sp.Le(Nat.add(max, A.Dir.end(ds)), 1n+q), +flat: A.Flat.is(f, ds, max)) -> Me0.Roomed(ds, max, n, s, Room.run(own9, 1n+q, n, s, fs)):
  (_, ((+w0, (gap, (_, (_, n6)))), _)) = flat
  room.at(own9, q, n, ds, max, s, f, fs, found, most, ask, hf, hm, flat, steps, w0, n6, gap)

def room.run(+own9: Ow.Own, k: Nat, +n: Nat, +ds: List<&2, A.Blk>, +max: Nat, +fs: List<&2, Nt.Fun>, +found: Me0.Room.found(fs), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +ask: Sp.Le(n, U32.to_nat(Sp.Ask.most())), +s: Nt.State, +f: Nt.Wd,
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hm: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +steps: Sp.Le(Nat.add(max, A.Dir.end(ds)), k)) -> Me0.Roomed(ds, max, n, s, Room.run(own9, k, n, s, fs)):
  match k:
    case 0n:
      K.ff(Me0.Roomed(ds, max, n, s, Room.run(own9, 0n, n, s, fs)), L.lin([max, A.Dir.end(ds)], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.C{0n}}, L.F{L.C{8n}, L.V{1n}}], (steps, (Am.end.low(ds), Unit{})), {==}))
    case 1n+(+q):
      room.split(own9, q, n, ds, max, s, f, fs, found, most, ask, hf, hm, steps, flat)
