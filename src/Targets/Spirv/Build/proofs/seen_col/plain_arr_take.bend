# arr_take.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/arr_take.bend as Me0
import ./plain_gc_does.bend as D0
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../../Compiler/Runtime/proofs/gc_copy.bend as Gc
import ../../../../../Compiler/Runtime/proofs/arr_dir.bend as Ad
import ../../../../../Compiler/Runtime/proofs/arr_mem.bend as Am
import ../../../../../Compiler/Runtime/proofs/arr_state.bend as As
import ../../../../../Compiler/Runtime/proofs/arr_push.bend as Au
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/arr_look.bend as Al
import ../../../../../Compiler/Runtime/proofs/arr_fill.bend as Af
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M

def Take.run(+own9: Gv9.Low, +k: Nat, +b: Nat, +m: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.array.take()}, [Nt.Wd.adr{b}, Nt.Wd.num{m}], s, fs)

def take.start(+own9: Gv9.Low, s: Nt.State, +q: Nat, +b: Nat, +m: Nat, +g: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Take.found(fs), +hf: {Nt.State.flat(s) == g : Nt.Wd}, +in4: Sp.Le(5n, A.Flat.end(g)), +a: Nat, +v: Nat, +i4: A.Is(Nt.Flat.ws(g), 4n, Nt.Wd.num{a}), +ev: {Me0.Left.exp(m, a) == Some{Nt.Wd.num{v}} : Maybe<&2, Nt.Wd>}, +o: Nt.Res,
  h: D0.Does(own9, Me0.Take.tail(), q, Me0.Take.ls(b, m, a), Ao.With(s, Me0.Left.f(g, v)), fs, o)) -> {Take.run(own9, 1n+q, b, m, s, fs) == o : Nt.Res}:
  match s:
    case Nt.State{+mm, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{mm, gs, pages, max, oks} : Nt.State}
      D0.fun.run(own9, Rt.Fun.array.take(), q, [Nt.Wd.adr{b}, Nt.Wd.num{m}], s0, fs, o, found, {==},
        (Nt.Wd.num{a}, (Ao.fetch(s0, g, Some{Nt.Wd.adr{4n}}, 4n, Nt.Wd.num{a}, hf, {==}, in4, i4),
          (Nt.Wd.num{v}, (Ao.With(s0, Me0.Left.f(g, v)), (ev, (Ao.store(s0, g, Some{Nt.Wd.adr{4n}}, 4n, Nt.Wd.num{v}, hf, {==}, in4), h)))))), {==})

def tail.high(+own9: Gv9.Low, s4: Nt.State, +f4: Nt.Wd, +q: Nat, +b: Nat, +m: Nat, +a: Nat, +fs: List<&2, Nt.Fun>, +w: Nat, +hf: {Nt.State.flat(s4) == f4 : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f4)), +some: Sp.Le(1n, A.Flat.end(f4)), +hi: Sp.Le(Nat.add(m, b), A.Flat.end(f4)), +wb: Sp.Le(w, b), +i0: A.Is(Nt.Flat.ws(f4), 0n, Nt.Wd.num{w})) ->
  D0.Does(own9, Me0.Take.tail(), q, Me0.Take.ls(b, m, a), s4, fs, Nt.Res.ret{Nt.Wd.num{0n}, Me0.High.s(s4, f4, Nat.add(m, b))}):
  match s4:
    case Nt.State{+mm, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{mm, gs, pages, max, oks} : Nt.State}
      +e = {Nat.add(m, b) : Nat}
      +z = {Nt.Wd.num{e} : Nt.Wd}
      +fe = {Ft.below(e, A.Flat.end(f4), c, hi) : {Nt.Nat.fits(e) == True{} : Bool}}
      (Nt.Wd.num{w}, (Ao.fetch(s0, f4, Some{Nt.Wd.adr{0n}}, 0n, Nt.Wd.num{w}, hf, {==}, some, i0),
        Inr{(Me0.before(b, w, False{}, Me0.fits.less(w, e, K.le.trans(w, b, e, wb, L.le.up(m, b)), fe), O.lt.no(b, w, wb)), (z, (Ao.With(s0, Ao.Wrote(f4, 0n, z)), (Me0.end.exp(b, m, fe), (Ao.store(s0, f4, Some{Nt.Wd.adr{0n}}, 0n, z, hf, {==}, some),
          (Nt.Wd.num{0n}, ({==}, {==})))))))}))

def tail.low(+own9: Gv9.Low, s4: Nt.State, +f4: Nt.Wd, +q: Nat, +b: Nat, +m: Nat, +a: Nat, +fs: List<&2, Nt.Fun>, +w: Nat, +g: Nat, +c: Nat, +hf: {Nt.State.flat(s4) == f4 : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(f4)), +some: Sp.Le(8n, A.Flat.end(f4)),
  +inw: Sp.Le(w, A.Flat.end(f4)), +wb: Sp.Le(1n+b, w), +ge: {Nat.add(Nat.add(m, b), 2n+c) == g : Nat}, +ing: Sp.Le(g, A.Flat.end(f4)), +i0: A.Is(Nt.Flat.ws(f4), 0n, Nt.Wd.num{w}), +i3: A.Is(Nt.Flat.ws(f4), 3n, Nt.Wd.num{g})) ->
  D0.Does(own9, Me0.Take.tail(), q, Me0.Take.ls(b, m, a), s4, fs, Nt.Res.ret{Nt.Wd.num{0n}, Me0.Low.s(s4, f4, Nat.add(m, b), c)}):
  match s4:
    case Nt.State{+mm, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{mm, gs, pages, max, oks} : Nt.State}
      +e = {Nat.add(m, b) : Nat}
      +end = A.Flat.end(f4)
      +z = {Nt.Wd.num{e} : Nt.Wd}
      +x = {Me0.End.exp(b, m) : Maybe<&2, Nt.Wd>}
      +le = {L.le.eq(Nat.add(e, 2n+c), g, ge) : Sp.Le(Nat.add(e, 2n+c), g)}
      +in1 = {L.lin([e, c, g, end], L.P{L.C{2n}, L.V{0n}}, L.V{3n}, [L.F{L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}, L.V{2n}}, L.F{L.V{2n}, L.V{3n}}], (le, (ing, Unit{})), {==}) : Sp.Le(2n+e, end)}
      +in0 = {K.le.trans(1n+e, 2n+e, end, L.le.up(1n, 1n+e), in1) : Sp.Le(1n+e, end)}
      +fe = {Ft.below(e, end, cap, K.le.trans(e, 1n+e, end, L.le.up(1n, e), in0)) : {Nt.Nat.fits(e) == True{} : Bool}}
      +fc = {Ft.below(2n+c, end, cap, L.lin([e, c, g, end], L.P{L.C{2n}, L.V{1n}}, L.V{3n}, [L.F{L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}, L.V{2n}}, L.F{L.V{2n}, L.V{3n}}], (le, (ing, Unit{})), {==})) : {Nt.Nat.fits(2n+c) == True{} : Bool}}
      +ex = {Me0.end.exp(b, m, fe) : {x == Some{z} : Maybe<&2, Nt.Wd>}}
      +f0 = Me0.Low.f0(f4, e)
      +f1 = Me0.Low.f1(f4, e, c)
      +f2 = Me0.Low.f2(f4, e, c)
      +s1 = Ao.With(s0, f0)
      +s2 = Ao.With(s1, f1)
      (Nt.Wd.num{w}, (Ao.fetch(s0, f4, Some{Nt.Wd.adr{0n}}, 0n, Nt.Wd.num{w}, hf, {==}, K.le.trans(1n, 8n, end, {==}, some), i0),
        Inl{(Me0.before(b, w, True{}, Ft.below(w, end, cap, inw), O.lt.yes(b, w, wb)), (Nt.Wd.num{g}, (Ao.fetch(s0, f4, Some{Nt.Wd.adr{3n}}, 3n, Nt.Wd.num{g}, hf, {==}, K.le.trans(4n, 8n, end, {==}, some), i3),
          (Nt.Wd.num{0n}, (s1, ({==}, (Ao.store(s0, f4, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{0n}}, x), e, Nt.Wd.num{0n}, hf, Ao.op.at(Nt.Op.plus{}, Some{Nt.Wd.adr{0n}}, x, Nt.Wd.adr{0n}, z, Some{Nt.Wd.adr{e}}, {==}, ex, Ao.plus(0n, e, e, K.add.zero(e), fe)), in0),
            (Nt.Wd.num{2n+c}, (s2, (Ao.op.at(Nt.Op.sub{}, Some{Nt.Wd.num{g}}, x, Nt.Wd.num{g}, z, Some{Nt.Wd.num{2n+c}}, {==}, ex, (%ge : {Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{_}, z) == Some{Nt.Wd.num{2n+c}} : Maybe<&2, Nt.Wd>}; Gc.less(e, 2n+c, fc))),
              (Ao.store(s1, f0, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{1n}}, x), 1n+e, Nt.Wd.num{2n+c}, Ao.flat.with(s0, f0), Ao.op.at(Nt.Op.plus{}, Some{Nt.Wd.adr{1n}}, x, Nt.Wd.adr{1n}, z, Some{Nt.Wd.adr{1n+e}}, {==}, ex, Ao.plus(1n, e, 1n+e, L.ring([e], L.P{L.V{0n}, L.C{1n}}, L.P{L.C{1n}, L.V{0n}}, {==}, {==}), Ft.below(1n+e, end, cap, in0))), in1),
                (z, (Ao.With(s2, f2), (ex, (Ao.store(s2, f1, Some{Nt.Wd.adr{2n}}, 2n, z, Ao.flat.with(s1, f1), {==}, K.le.trans(3n, 8n, end, {==}, some)),
                  (Nt.Wd.num{0n}, ({==}, {==})))))))))))))))))}))

def take.high(+own9: Gv9.Low, +q: Nat, +y: A.Blk, +b: Nat, +m: Nat, +hs: List<&2, Am.Put>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Take.found(fs), +hf: {Nt.State.flat(s) == Me0.Wrote(f, hs) : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), new: @+a: Nat -> @+zs: List<&2, A.Blk> -> A.Blk.linked(y, a, zs),
  +flat: A.Flat.is(f, ds, max), +ins: Au.Inside(hs, b, Nat.add(m, b)), +rd: Me0.Ready(y, b, m, Am.Puts(hs, Nt.Flat.ws(f))), +hi: Sp.Le(Nat.add(m, b), A.Flat.end(f)), +low: Sp.Le(8n, b), +eb: {A.Dir.end(ds) == b : Nat}, +a: Nat, +i4: A.Is(Am.Puts(hs, Nt.Flat.ws(f)), 4n, Nt.Wd.num{a}),
  w0: Hp.Ex(Nat, w => Sp.And(A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{w}), Sp.Le(w, A.Dir.end(ds)))), l: Me0.Left.is(m, a)) -> Me0.Taken(ds, max, s, Take.run(own9, 1n+q, b, m, s, fs), b, y):
  (+w, (+i0, +wl)) = w0
  (+v, (+fv, +ev)) = l
  +ws = Nt.Flat.ws(f)
  +end = A.Flat.end(f)
  +e = {Nat.add(m, b) : Nat}
  +g = {Me0.Wrote(f, hs) : Nt.Wd}
  +f4 = Me0.Left.f(g, v)
  +s4 = Ao.With(s, f4)
  +f5 = Ao.Wrote(f4, 0n, Nt.Wd.num{e})
  +u = {Me0.High.s(s4, f4, e) : Nt.State}
  +e8 = {K.le.trans(8n, e, end, K.le.trans(8n, b, e, low, L.le.up(m, b)), hi) : Sp.Le(8n, end)}
  +wb = {K.le.trans(w, A.Dir.end(ds), b, wl, L.le.eq(A.Dir.end(ds), b, eb)) : Sp.Le(w, b)}
  +i1 = {Am.is.out(hs, ws, 0n, 1n, 0n, Nt.Wd.num{w}, {==}, {==}, Au.out.below(hs, b, e, 0n, 1n, K.le.trans(1n, 8n, b, {==}, low), ins), i0) : A.Is(Am.Puts(hs, ws), 0n, Nt.Wd.num{w})}
  Me0.taken.of(ds, max, s, Take.run(own9, 1n+q, b, m, s, fs), b, y, u, f5,
    take.start(own9, s, q, b, m, g, fs, found, hf, K.le.trans(5n, 8n, end, {==}, e8), a, v, i4, ev, Nt.Res.ret{Nt.Wd.num{0n}, u},
      tail.high(own9, s4, f4, q, b, m, a, fs, w, Ao.flat.with(s, f4), Me0.cap.wrote(f, hs, v, c), K.le.trans(1n, 8n, end, {==}, e8), hi, wb, Am.is.out([Am.Put{4n, Nt.Wd.num{v}}], Am.Puts(hs, ws), 0n, 1n, 0n, Nt.Wd.num{w}, {==}, {==}, (Inr{{==}}, Unit{}), i1))),
    Me0.step.moves(s, s4, f5, As.moves.with(s, f4)), Ao.flat.with(s4, f5),
    Me0.put.eq(ds, max, f, hs, Me0.High(e, v), b, y, (Con{y, ds}, (Me0.high.is(y, m, hs, ds, max, f, b, v, new, fv, eb, ins, rd, hi, flat), (Inl{(eb, {==})}, Ad.stay.up(ds, y, ds, Ad.stay.refl(ds)))))))

def take.low(+own9: Gv9.Low, +q: Nat, +y: A.Blk, +b: Nat, +m: Nat, +hs: List<&2, Am.Put>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +c: Nat, +fs: List<&2, Nt.Fun>, +found: Me0.Take.found(fs), +hf: {Nt.State.flat(s) == Me0.Wrote(f, hs) : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), new: @+a: Nat -> @+zs: List<&2, A.Blk> -> A.Blk.linked(y, a, zs),
  +flat: A.Flat.is(f, ds, max), +ins: Au.Inside(hs, b, Nat.add(m, b)), +rd: Me0.Ready(y, b, m, Am.Puts(hs, Nt.Flat.ws(f))), +low: Sp.Le(8n, b), +has: A.Dir.has(ds, b, A.Gap{Nat.add(c, m)}), +i3: A.Is(Nt.Flat.ws(f), 3n, Nt.Wd.num{2n+Nat.add(Nat.add(c, m), b)}), +top: Sp.Le(A.Dir.end(ds), A.Flat.end(f)),
  +i0: A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{A.Dir.end(ds)}), +a: Nat, +i4: A.Is(Am.Puts(hs, Nt.Flat.ws(f)), 4n, Nt.Wd.num{a}), l: Me0.Left.is(m, a)) -> Me0.Taken(ds, max, s, Take.run(own9, 1n+q, b, m, s, fs), b, y):
  (+v, (+fv, +ev)) = l
  +ws = Nt.Flat.ws(f)
  +w = A.Dir.end(ds)
  +end = A.Flat.end(f)
  +e = {Nat.add(m, b) : Nat}
  +z = {2n+Nat.add(Nat.add(c, m), b) : Nat}
  +g = {Me0.Wrote(f, hs) : Nt.Wd}
  +f4 = Me0.Left.f(g, v)
  +s4 = Ao.With(s, f4)
  +g0 = Me0.Low.f0(f4, e)
  +g1 = Me0.Low.f1(f4, e, c)
  +g2 = Me0.Low.f2(f4, e, c)
  +u = {Me0.Low.s(s4, f4, e, c) : Nt.State}
  +e8 = {K.le.trans(8n, w, end, Am.end.low(ds), top) : Sp.Le(8n, end)}
  +zw = {Al.has.low(ds, b, A.Gap{Nat.add(c, m)}, has) : Sp.Le(z, w)}
  +i1 = {Am.is.out(hs, ws, 0n, 1n, 0n, Nt.Wd.num{w}, {==}, {==}, Au.out.below(hs, b, e, 0n, 1n, K.le.trans(1n, 8n, b, {==}, low), ins), i0) : A.Is(Am.Puts(hs, ws), 0n, Nt.Wd.num{w})}
  +j3 = {Am.is.out(hs, ws, 3n, 4n, 3n, Nt.Wd.num{z}, {==}, {==}, Au.out.below(hs, b, e, 3n, 4n, K.le.trans(4n, 8n, b, {==}, low), ins), i3) : A.Is(Am.Puts(hs, ws), 3n, Nt.Wd.num{z})}
  Me0.taken.of(ds, max, s, Take.run(own9, 1n+q, b, m, s, fs), b, y, u, g2,
    take.start(own9, s, q, b, m, g, fs, found, hf, K.le.trans(5n, 8n, end, {==}, e8), a, v, i4, ev, Nt.Res.ret{Nt.Wd.num{0n}, u},
      tail.low(own9, s4, f4, q, b, m, a, fs, w, z, c, Ao.flat.with(s, f4), Me0.cap.wrote(f, hs, v, cap), e8, top, L.lin([c, m, b, w], L.P{L.C{1n}, L.V{2n}}, L.V{3n}, [L.F{L.P{L.C{2n}, L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}}, L.V{3n}}], (zw, Unit{}), {==}), L.ring([c, m, b], L.P{L.P{L.V{1n}, L.V{2n}}, L.P{L.C{2n}, L.V{0n}}}, L.P{L.C{2n}, L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}}, {==}, {==}), K.le.trans(z, w, end, zw, top),
        Am.is.out([Am.Put{4n, Nt.Wd.num{v}}], Am.Puts(hs, ws), 0n, 1n, 0n, Nt.Wd.num{w}, {==}, {==}, (Inr{{==}}, Unit{}), i1), Am.is.out([Am.Put{4n, Nt.Wd.num{v}}], Am.Puts(hs, ws), 3n, 4n, 3n, Nt.Wd.num{z}, {==}, {==}, (Inr{{==}}, Unit{}), j3))),
    Me0.step.moves(s, Ao.With(Ao.With(s4, g0), g1), g2, Me0.step.moves(s, Ao.With(s4, g0), g1, Me0.step.moves(s, s4, g0, As.moves.with(s, f4)))), Ao.flat.with(Ao.With(Ao.With(s4, g0), g1), g2),
    Me0.put.eq(ds, max, f, hs, Me0.Low(e, v, c), b, y, Me0.low.is(y, m, hs, ds, max, f, b, v, c, new, fv, has, i3, ins, rd, flat)))

def take.at(+own9: Gv9.Low, +q: Nat, +y: A.Blk, +b: Nat, +m: Nat, +hs: List<&2, Am.Put>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Take.found(fs), +hf: {Nt.State.flat(s) == Me0.Wrote(f, hs) : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), new: @+a: Nat -> @+zs: List<&2, A.Blk> -> A.Blk.linked(y, a, zs),
  +flat: A.Flat.is(f, ds, max), +ins: Au.Inside(hs, b, Nat.add(m, b)), +rd: Me0.Ready(y, b, m, Am.Puts(hs, Nt.Flat.ws(f))), +hi: Sp.Le(Nat.add(m, b), A.Flat.end(f)), +low: Sp.Le(8n, b), +w0: A.Ends.at(ds, Nt.Flat.ws(f)), +top: Sp.Le(A.Dir.end(ds), A.Flat.end(f)), +a: Nat, +i4: A.Is(Am.Puts(hs, Nt.Flat.ws(f)), 4n, Nt.Wd.num{a}), l: Me0.Left.is(m, a), place: Af.Place(ds, Nt.Flat.ws(f), m, b)) ->
  Me0.Taken(ds, max, s, Take.run(own9, 1n+q, b, m, s, fs), b, y):
  match place:
    case Inl{+eb}:
      take.high(own9, q, y, b, m, hs, ds, max, s, f, fs, found, hf, c, new, flat, ins, rd, hi, low, eb, a, i4, Me0.ends.num(ds, Nt.Flat.ws(f), w0), l)
    case Inr{Tuple{+d, Tuple{+has, Tuple{_, i3}}}}:
      take.low(own9, q, y, b, m, hs, ds, max, s, f, d, fs, found, hf, c, new, flat, ins, rd, low, has, i3, top, Me0.zero.word(ds, Nt.Flat.ws(f), b, A.Gap{Nat.add(d, m)}, has, w0), a, i4, l)

def take.run(+own9: Gv9.Low, +q: Nat, +y: A.Blk, +b: Nat, +m: Nat, +hs: List<&2, Am.Put>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Take.found(fs), +hf: {Nt.State.flat(s) == Me0.Wrote(f, hs) : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), new: @+a: Nat -> @+zs: List<&2, A.Blk> -> A.Blk.linked(y, a, zs),
  +flat: A.Flat.is(f, ds, max), +place: Af.Place(ds, Nt.Flat.ws(f), m, b), +ins: Au.Inside(hs, b, Nat.add(m, b)), +rd: Me0.Ready(y, b, m, Am.Puts(hs, Nt.Flat.ws(f))), +hi: Sp.Le(Nat.add(m, b), A.Flat.end(f))) -> Me0.Taken(ds, max, s, Take.run(own9, 1n+q, b, m, s, fs), b, y):
  (_, ((+w0, (_, ((+a, (+i4, +fa)), _))), (_, (+top, _)))) = flat
  +ws = Nt.Flat.ws(f)
  +low = {Af.place.low(ds, ws, m, b, place) : Sp.Le(8n, b)}
  take.at(own9, q, y, b, m, hs, ds, max, s, f, fs, found, hf, c, new, flat, ins, rd, hi, low, w0, top, a, Am.is.out(hs, ws, 4n, 5n, 4n, Nt.Wd.num{a}, {==}, {==}, Au.out.below(hs, b, Nat.add(m, b), 4n, 5n, K.le.trans(5n, 8n, b, {==}, low), ins), i4), Me0.left.of(m, a, fa, M.le.or(a, m)), place)
