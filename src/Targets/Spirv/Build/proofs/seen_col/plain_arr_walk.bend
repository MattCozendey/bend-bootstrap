# arr_walk.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/arr_walk.bend as Me0
import ./plain_arr_gap.bend as Agp0
import ./plain_arr_live.bend as Li0
import ./plain_gc_does.bend as D0
import ../../../../../Compiler/Runtime/proofs/arr_gap.bend as Agp
import ../../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/arr_marks.bend as Mk
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/arr_bare.bend as Ab
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../../Compiler/Runtime/proofs/arr_take.bend as Ak
import ../../../../../Compiler/Runtime/proofs/arr_state.bend as As
import ../../../../../Compiler/Runtime/proofs/arr_mem.bend as Am
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/arr_live.bend as Li
import ../../../../../Compiler/Runtime/proofs/arr_look.bend as Al

def Walk.run(+own9: Gv9.Low, +q: Nat, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, q, Nt.Fn.rt{Rt.Rt.tidy.walk()}, [Nt.Wd.adr{b}, Nt.Wd.adr{g}, Nt.Wd.adr{e}, Nt.Wd.num{f}, Nt.Wd.num{k}], s, fs)

def step.run(+own9: Gv9.Low, s: Nt.State, +y: Rt.Layout, +z: Nat, +q: Nat, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +c: Nat, +v: Nat, +top: Nat, +o: Nt.Res, +fs: List<&2, Nt.Fun>, +found: Me0.Walk.found(y, z, fs), +cap: Ft.Cap(Sp.Pages.most(), top), +lt: Sp.Le(1n+b, c), +ce: Sp.Le(c, e),
  +fy: Sp.Le(Nat.add(Mk.Group(e), e), top), +nx: {Agp0.Next.run(own9, q, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{c}, s} : Nt.Res},
  +lv: {Li0.Live.run(own9, q, Nat.add(Mk.Group(b), e), Nat.add(Mk.Group(Nat.sub(c, 1n)), e), s, fs) == Nt.Res.ret{Nt.Wd.num{v}, s} : Nt.Res},
  h: D0.Does(own9, Me0.Step.code(), q, [Nt.Wd.adr{b}, Nt.Wd.adr{g}, Nt.Wd.adr{e}, Nt.Wd.num{f}, Nt.Wd.num{k}, Nt.Wd.adr{c}, Nt.Wd.num{v}], s, fs, o)) -> {Walk.run(own9, 1n+q, b, g, e, f, k, s, fs) == o : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      (code, _) = found
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +wb = {Nt.Wd.adr{b} : Nt.Wd}
      +we = {Nt.Wd.adr{e} : Nt.Wd}
      +l = Nat.sub(c, 1n)
      +ls = {Me0.sub.one(c) : Sp.Le(l, c)}
      +be = {K.le.trans(b, c, e, K.le.trans(b, 1n+b, c, L.le.up(1n, b), lt), ce) : Sp.Le(b, e)}
      +le = {K.le.trans(l, c, e, ls, ce) : Sp.Le(l, e)}
      +et = {K.le.trans(e, Nat.add(Mk.Group(e), e), top, L.le.up(Mk.Group(e), e), fy) : Sp.Le(e, top)}
      +fb = {Ft.below(b, top, cap, K.le.trans(b, e, top, be, et)) : {Nt.Nat.fits(b) == True{} : Bool}}
      +fl = {Ft.below(l, top, cap, K.le.trans(l, e, top, le, et)) : {Nt.Nat.fits(l) == True{} : Bool}}
      +x = Nat.add(Mk.Group(b), e)
      +zz = Nat.add(Mk.Group(l), e)
      +fx = {Ft.below(x, top, cap, K.le.trans(x, Nat.add(Mk.Group(e), e), top, L.le.right(Mk.Group(b), Mk.Group(e), e, Mk.group.up(b, e, be)), fy)) : {Nt.Nat.fits(x) == True{} : Bool}}
      +fz = {Ft.below(zz, top, cap, K.le.trans(zz, Nat.add(Mk.Group(e), e), top, L.le.right(Mk.Group(l), Mk.Group(e), e, Mk.group.up(l, e, le)), fy)) : {Nt.Nat.fits(zz) == True{} : Bool}}
      +mi = Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{c}, Nt.Wd.num{1n})
      +g1 = Mk.Group.exp(Some{wb})
      +g2 = Mk.Group.exp(mi)
      +a1 = {Ao.op.at(Nt.Op.plus{}, Some{we}, g1, we, Nt.Wd.num{Mk.Group(b)}, Some{Nt.Wd.adr{x}}, {==}, Mk.group.exp(b, fb), Ao.plus(e, Mk.Group(b), x, {==}, fx)) : {Nt.Exp.op.run(Nt.Op.plus{}, Some{we}, g1) == Some{Nt.Wd.adr{x}} : Maybe<&2, Nt.Wd>}}
      +a2 = {Ao.op.at(Nt.Op.plus{}, Some{we}, g2, we, Nt.Wd.num{Mk.Group(l)}, Some{Nt.Wd.adr{zz}}, {==}, Me0.group.at(mi, l, fl, O.minus(c, 1n, K.le.trans(1n, 1n+b, c, K.le.of_zero(b), lt), fl)), Ao.plus(e, Mk.Group(l), zz, {==}, fz)) : {Nt.Exp.op.run(Nt.Op.plus{}, Some{we}, g2) == Some{Nt.Wd.adr{zz}} : Maybe<&2, Nt.Wd>}}
      D0.fun.run(own9, Rt.Fun.tidy.walk(y, z), q, [wb, Nt.Wd.adr{g}, we, Nt.Wd.num{f}, Nt.Wd.num{k}], s0, fs, o, code, {==},
        Inr{(Agp.not.end(b, e, K.le.trans(1n+b, c, e, lt, ce)), ([wb], (Nt.Wd.adr{c}, (s0, ({==}, (nx, ([Nt.Wd.adr{x}, Nt.Wd.adr{zz}], (Nt.Wd.num{v}, (s0,
          (Ao.cons(Nt.Exp.op.run(Nt.Op.plus{}, Some{we}, g1), Nt.Wd.adr{x}, Nt.Wds.cons(Nt.Exp.op.run(Nt.Op.plus{}, Some{we}, g2), Some{Nil{}}), [Nt.Wd.adr{zz}], a1, Ao.cons(Nt.Exp.op.run(Nt.Op.plus{}, Some{we}, g2), Nt.Wd.adr{zz}, Some{Nil{}}, Nil{}, a2, {==})),
            (lv, h)))))))))))}, {==})

def step.dead(+own9: Gv9.Low, s: Nt.State, +q: Nat, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +c: Nat, +o: Nt.Res, +fs: List<&2, Nt.Fun>, h: {Walk.run(own9, q, c, g, e, f, k, s, fs) == o : Nt.Res}) ->
  D0.Does(own9, Me0.Step.code(), q, [Nt.Wd.adr{b}, Nt.Wd.adr{g}, Nt.Wd.adr{e}, Nt.Wd.num{f}, Nt.Wd.num{k}, Nt.Wd.adr{c}, Nt.Wd.num{0n}], s, fs, o):
  match s:
    case Nt.State{_, _, _, _, _}:
      Inl{({==}, ([Nt.Wd.adr{c}, Nt.Wd.adr{g}, Nt.Wd.adr{e}, Nt.Wd.num{f}, Nt.Wd.num{k}], ({==}, h)))}

def step.bare(+own9: Gv9.Low, s: Nt.State, +q: Nat, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +c: Nat, +x: A.Blk, +ws: List<&2, Nt.Wd>, +pg: Nat, +o: Nt.Res, +fs: List<&2, Nt.Fun>, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +hb: Sp.Le(2n+b, Nat.mul(pg, Nt.Page.words())),
  +top: Agp.Tops(x, b), +hw: A.Is(ws, b, Nt.Wd.num{Ab.Head(x, b)}), h: D0.Does(own9, Me0.Live.code(), q, [Nt.Wd.adr{b}, Nt.Wd.adr{g}, Nt.Wd.adr{e}, Nt.Wd.num{f}, Nt.Wd.num{k}, Nt.Wd.adr{c}, Nt.Wd.num{1n}, Nt.Wd.num{Ab.Head(x, b)}], Mk.At(s, ws, pg, b, Nt.Wd.num{Ab.Head(Ab.Bare(x), b)}), fs, o)) ->
  D0.Does(own9, Me0.Step.code(), q, [Nt.Wd.adr{b}, Nt.Wd.adr{g}, Nt.Wd.adr{e}, Nt.Wd.num{f}, Nt.Wd.num{k}, Nt.Wd.adr{c}, Nt.Wd.num{1n}], s, fs, o):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +end = Nat.mul(pg, Nt.Page.words())
      +f0 = {Nt.Wd.flat{ws, pg} : Nt.Wd}
      +w = {Nt.Wd.num{Ab.Head(x, b)} : Nt.Wd}
      +v = {Nt.Wd.num{Ab.Head(Ab.Bare(x), b)} : Nt.Wd}
      +in = {K.le.trans(1n+b, 2n+b, end, L.le.up(1n, 1n+b), hb) : Sp.Le(1n+b, end)}
      Inr{({==}, (w, (Ao.fetch(s0, f0, Some{Nt.Wd.adr{b}}, b, w, hf, {==}, in, hw), (v, (Mk.At(s0, ws, pg, b, v), (Ab.first.exp(x, b, Ft.below(2n+b, end, cap, hb), top), (Ao.store(s0, f0, Some{Nt.Wd.adr{b}}, b, v, hf, {==}, in), h)))))))}

def step.same(+own9: Gv9.Low, s: Nt.State, +q: Nat, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +c: Nat, +p: Nat, +o: Nt.Res, +fs: List<&2, Nt.Fun>, +eq: {g == b : Nat}, h: {Walk.run(own9, q, c, c, e, f, k, s, fs) == o : Nt.Res}) ->
  D0.Does(own9, Me0.Live.code(), q, [Nt.Wd.adr{b}, Nt.Wd.adr{g}, Nt.Wd.adr{e}, Nt.Wd.num{f}, Nt.Wd.num{k}, Nt.Wd.adr{c}, Nt.Wd.num{1n}, Nt.Wd.num{p}], s, fs, o):
  match s:
    case Nt.State{_, _, _, _, _}:
      Inl{(O.some(Bool, Nat.is_eq(g, b), True{}, (%eq : {Nat.is_eq(g, _) == True{} : Bool}; K.eq.refl(g))), ([Nt.Wd.adr{c}, Nt.Wd.adr{c}, Nt.Wd.adr{e}, Nt.Wd.num{f}, Nt.Wd.num{k}], ({==}, h)))}

def step.gap(+own9: Gv9.Low, s: Nt.State, +q: Nat, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +k2: Nat, +c: Nat, +p: Nat, +m: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +o: Nt.Res, +fs: List<&2, Nt.Fun>, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +eb: {2n+Nat.add(m, g) == b : Nat}, +hb: Sp.Le(b, Nat.mul(pg, Nt.Page.words())),
  +ek: {Me0.Most.exp(Some{Nt.Wd.num{k}}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{b}, Nt.Wd.adr{g})) == Some{Nt.Wd.num{k2}} : Maybe<&2, Nt.Wd>}, h: {Walk.run(own9, q, c, c, e, Me0.Pick(f, g), k2, Me0.Two.s(s, ws, pg, g, m), fs) == o : Nt.Res}) ->
  D0.Does(own9, Me0.Live.code(), q, [Nt.Wd.adr{b}, Nt.Wd.adr{g}, Nt.Wd.adr{e}, Nt.Wd.num{f}, Nt.Wd.num{k}, Nt.Wd.adr{c}, Nt.Wd.num{1n}, Nt.Wd.num{p}], s, fs, o):
  match s:
    case Nt.State{+m0, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m0, gs, pages, max, oks} : Nt.State}
      +top = Nat.mul(pg, Nt.Page.words())
      +f0 = {Nt.Wd.flat{ws, pg} : Nt.Wd}
      +ws1 = Nt.Flat.sets(ws, g, Nt.Wd.num{0n})
      +f1 = {Nt.Wd.flat{ws1, pg} : Nt.Wd}
      +wg = {Nt.Wd.adr{g} : Nt.Wd}
      +gb = {L.le.skip(2n, m, g, b, L.le.eq(2n+Nat.add(m, g), b, eb)) : Sp.Le(2n+g, b)}
      +in1 = {K.le.trans(2n+g, b, top, gb, hb) : Sp.Le(2n+g, top)}
      +in0 = {K.le.trans(1n+g, 2n+g, top, L.le.up(1n, 1n+g), in1) : Sp.Le(1n+g, top)}
      +fg = {Ft.below(g, top, cap, K.le.trans(g, 1n+g, top, L.le.up(1n, g), in0)) : {Nt.Nat.fits(g) == True{} : Bool}}
      +fm = {Ft.below(2n+m, top, cap, K.le.trans(2n+m, b, top, L.lin([g, m, b], L.P{L.C{2n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.C{2n}, L.P{L.V{1n}, L.V{0n}}}, L.V{2n}}], (L.le.eq(2n+Nat.add(m, g), b, eb), Unit{}), {==}), hb)) : {Nt.Nat.fits(2n+m) == True{} : Bool}}
      +sp = {Me0.span.at(b, g, m, eb, fm) : {Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{b}, wg) == Some{Nt.Wd.num{2n+m}} : Maybe<&2, Nt.Wd>}}
      +ls = {[Nt.Wd.adr{c}, Nt.Wd.adr{c}, Nt.Wd.adr{e}, Nt.Wd.num{Me0.Pick(f, g)}, Nt.Wd.num{k2}] : List<&2, Nt.Wd>}
      +xf = Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.eq{}, Some{Nt.Wd.num{f}}, Some{Nt.Wd.num{0n}}), Nt.Op.run(Nt.Op.span{}, wg, Nt.Wd.adr{0n}), Some{Nt.Wd.num{f}})
      +xk = Me0.Most.exp(Some{Nt.Wd.num{k}}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{b}, wg))
      Inr{(O.some(Bool, Nat.is_eq(g, b), False{}, M.ne.lt(g, b, K.le.trans(1n+g, 2n+g, b, L.le.up(1n, 1n+g), gb))), (Nt.Wd.num{0n}, (Mk.At(s0, ws, pg, g, Nt.Wd.num{0n}), ({==}, (Ao.store(s0, f0, Some{wg}, g, Nt.Wd.num{0n}, hf, {==}, in0),
        (Nt.Wd.num{2n+m}, (Me0.Two.s(s0, ws, pg, g, m), (sp, (Ao.store(Mk.At(s0, ws, pg, g, Nt.Wd.num{0n}), f1, Nt.Op.run(Nt.Op.plus{}, wg, Nt.Wd.num{1n}), 1n+g, Nt.Wd.num{2n+m}, Ao.flat.with(s0, f1), Ao.plus(g, 1n, 1n+g, {==}, Ft.below(1n+g, top, cap, in0)), in1),
          (ls, (Ao.cons(Some{Nt.Wd.adr{c}}, Nt.Wd.adr{c}, Nt.Wds.cons(Some{Nt.Wd.adr{c}}, Nt.Wds.cons(Some{Nt.Wd.adr{e}}, Nt.Wds.cons(xf, Nt.Wds.cons(xk, Some{Nil{}})))), [Nt.Wd.adr{c}, Nt.Wd.adr{e}, Nt.Wd.num{Me0.Pick(f, g)}, Nt.Wd.num{k2}], {==},
            Ao.cons(Some{Nt.Wd.adr{c}}, Nt.Wd.adr{c}, Nt.Wds.cons(Some{Nt.Wd.adr{e}}, Nt.Wds.cons(xf, Nt.Wds.cons(xk, Some{Nil{}}))), [Nt.Wd.adr{e}, Nt.Wd.num{Me0.Pick(f, g)}, Nt.Wd.num{k2}], {==},
              Ao.cons(Some{Nt.Wd.adr{e}}, Nt.Wd.adr{e}, Nt.Wds.cons(xf, Nt.Wds.cons(xk, Some{Nil{}})), [Nt.Wd.num{Me0.Pick(f, g)}, Nt.Wd.num{k2}], {==},
                Ao.cons(xf, Nt.Wd.num{Me0.Pick(f, g)}, Nt.Wds.cons(xk, Some{Nil{}}), [Nt.Wd.num{k2}], Me0.pick.exp(f, g, fg), Ao.cons(xk, Nt.Wd.num{k2}, Some{Nil{}}, Nil{}, ek, {==}))))), h)))))))))))}

def walk.end(+own9: Gv9.Low, s: Nt.State, +y: Rt.Layout, +z: Nat, +q: Nat, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +w: Nt.Wd, +h: Nat, +m: Nat, +tp: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>, +found: Me0.Walk.found(y, z, fs), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())),
  +be: {b == e : Nat}, +t8: Sp.Le(8n, Nat.mul(pg, Nt.Page.words())), +fg: {Nt.Nat.fits(g) == True{} : Bool}, +iw: A.Is(Nt.Flat.sets(Nt.Flat.sets(ws, 0n, Nt.Wd.num{g}), 2n, Nt.Wd.num{f}), 1n+f, w), +hw: Sp.Le(2n+f, Nat.mul(pg, Nt.Page.words())), +eh: {Me0.End.exp(f, w) == Some{Nt.Wd.num{h}} : Maybe<&2, Nt.Wd>},
  +tt: Me0.Top.is(s, tp), +em: {Me0.Left.exp(z, y, tp, g) == Some{Nt.Wd.num{m}} : Maybe<&2, Nt.Wd>}) -> {Walk.run(own9, 1n+q, b, g, e, f, k, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Me0.End.s(s, ws, pg, g, f, h, k, m)} : Nt.Res}:
  match s:
    case Nt.State{+m0, +gs, +pages, +max, +oks}:
      (code, _) = found
      +s0 = {Nt.State{m0, gs, pages, max, oks} : Nt.State}
      +top = Nat.mul(pg, Nt.Page.words())
      +w1 = Nt.Flat.sets(ws, 0n, Nt.Wd.num{g})
      +w2 = Nt.Flat.sets(w1, 2n, Nt.Wd.num{f})
      +w3 = Nt.Flat.sets(w2, 3n, Nt.Wd.num{h})
      +w4 = Nt.Flat.sets(w3, 6n, Nt.Wd.num{k})
      +w5 = Nt.Flat.sets(w4, 4n, Nt.Wd.num{m})
      +s1 = Mk.At(s0, ws, pg, 0n, Nt.Wd.num{g})
      +s2 = Mk.At(s1, w1, pg, 2n, Nt.Wd.num{f})
      +s3 = Mk.At(s2, w2, pg, 3n, Nt.Wd.num{h})
      +s4 = Mk.At(s3, w3, pg, 6n, Nt.Wd.num{k})
      +s5 = Mk.At(s4, w4, pg, 4n, Nt.Wd.num{m})
      D0.fun.run(own9, Rt.Fun.tidy.walk(y, z), q, [Nt.Wd.adr{b}, Nt.Wd.adr{g}, Nt.Wd.adr{e}, Nt.Wd.num{f}, Nt.Wd.num{k}], s0, fs, Nt.Res.ret{Nt.Wd.num{0n}, s5}, code, {==},
        Inl{(O.some(Bool, Nat.is_eq(b, e), True{}, (%be : {Nat.is_eq(b, _) == True{} : Bool}; K.eq.refl(b))),
          (Nt.Wd.num{g}, (s1, (Ao.num.adr(g, fg), (Ao.store(s0, Nt.Wd.flat{ws, pg}, Some{Nt.Wd.adr{0n}}, 0n, Nt.Wd.num{g}, hf, {==}, K.le.trans(1n, 8n, top, {==}, t8)),
            (Nt.Wd.num{f}, (s2, ({==}, (Ao.store(s1, Nt.Wd.flat{w1, pg}, Some{Nt.Wd.adr{2n}}, 2n, Nt.Wd.num{f}, Ao.flat.with(s0, Nt.Wd.flat{w1, pg}), {==}, K.le.trans(3n, 8n, top, {==}, t8)),
              (w, (Ao.fetch(s2, Nt.Wd.flat{w2, pg}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{1n}, Nt.Wd.num{f}), 1n+f, w, Ao.flat.with(s1, Nt.Wd.flat{w2, pg}), Ao.plus(1n, f, 1n+f, K.add.comm(f, 1n), Ft.below(1n+f, top, cap, K.le.trans(1n+f, 2n+f, top, L.le.up(1n, 1n+f), hw))), hw, iw),
                (Nt.Wd.num{h}, (s3, (eh, (Ao.store(s2, Nt.Wd.flat{w2, pg}, Some{Nt.Wd.adr{3n}}, 3n, Nt.Wd.num{h}, Ao.flat.with(s1, Nt.Wd.flat{w2, pg}), {==}, K.le.trans(4n, 8n, top, {==}, t8)),
                  (Nt.Wd.num{k}, (s4, ({==}, (Ao.store(s3, Nt.Wd.flat{w3, pg}, Some{Nt.Wd.adr{6n}}, 6n, Nt.Wd.num{k}, Ao.flat.with(s2, Nt.Wd.flat{w3, pg}), {==}, K.le.trans(7n, 8n, top, {==}, t8)),
                    (Nt.Wd.num{m}, (s5, ((%Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(gs, 4n), Some{Nt.Wd.adr{tp}}, tt) : {Me0.Most.exp(Nt.Op.run(Nt.Op.mul{}, Nt.Wd.num{Nt.Page.words()}, Nt.Wd.num{z}), Me0.Most.exp(Nt.Exp.op.run(Nt.Op.span{}, _, Some{Nt.Wd.adr{Rt.Layout.old(y)}}), Mk.Half.exp(Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{g}, Nt.Wd.adr{0n})))) == Some{Nt.Wd.num{m}} : Maybe<&2, Nt.Wd>}; em),
                      (Ao.store(s4, Nt.Wd.flat{w4, pg}, Some{Nt.Wd.adr{4n}}, 4n, Nt.Wd.num{m}, Ao.flat.with(s3, Nt.Wd.flat{w4, pg}), {==}, K.le.trans(5n, 8n, top, {==}, t8)), (Nt.Wd.num{0n}, ({==}, {==})))))))))))))))))))))))))}, {==})

def Walk.less(+own9: Gv9.Low, +xs: List<&2, A.Blk>, +q: Nat, +b: Nat, +e: Nat, +pg: Nat, +max: Nat, +tp: Nat, +fs: List<&2, Nt.Fun>) -> Type:
  @+s: Nt.State -> @+ws: List<&2, Nt.Wd> -> @+es: List<&2, A.Blk> -> @+g: Nat -> @+f: Nat -> @+k: Nat -> {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd} -> Me0.Top.is(s, tp) -> Me0.Stand(xs, b, g, e, f, k, es, ws, pg, max) -> Me0.Swept(xs, b, es, ws, max, e, s, Walk.run(own9, q, b, g, e, f, k, s, fs))

def end.word(+own9: Gv9.Low, +g: Nat, +f: Nat, +k: Nat, +b: Nat, +e: Nat, +w: Nt.Wd, +h: Nat, +m: Nat, +y: Rt.Layout, +z: Nat, +q: Nat, +tp: Nat, +s: Nt.State, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +found: Me0.Walk.found(y, z, fs), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())),
  +be: {b == e : Nat}, +t8: Sp.Le(8n, Nat.mul(pg, Nt.Page.words())), +gt: Sp.Le(g, Nat.mul(pg, Nt.Page.words())), +kt: Sp.Le(k, Nat.mul(pg, Nt.Page.words())), +tt: Me0.Top.is(s, tp), +in: A.Dir.in(es, ws), +eg: {A.Dir.end(es) == g : Nat}, +low: Me0.Low(ws, pg, max), +bs: Ab.Bares(es),
  +iw: A.Is(Nt.Flat.sets(Nt.Flat.sets(ws, 0n, Nt.Wd.num{g}), 2n, Nt.Wd.num{f}), 1n+f, w), +hw: Sp.Le(2n+f, Nat.mul(pg, Nt.Page.words())), +eh: {Me0.End.exp(f, w) == Some{Nt.Wd.num{h}} : Maybe<&2, Nt.Wd>}, +o: Me0.First.end(es, f, h), +em: {Me0.Left.exp(z, y, tp, g) == Some{Nt.Wd.num{m}} : Maybe<&2, Nt.Wd>}, +fm: {Nt.Nat.fits(m) == True{} : Bool}) ->
  Me0.Swept(Nil{}, b, es, ws, max, e, s, Walk.run(own9, 1n+q, b, g, e, f, k, s, fs)):
  +top = Nat.mul(pg, Nt.Page.words())
  +w1 = Nt.Flat.sets(ws, 0n, Nt.Wd.num{g})
  +w2 = Nt.Flat.sets(w1, 2n, Nt.Wd.num{f})
  +w3 = Nt.Flat.sets(w2, 3n, Nt.Wd.num{h})
  +w4 = Nt.Flat.sets(w3, 6n, Nt.Wd.num{k})
  +w5 = Nt.Flat.sets(w4, 4n, Nt.Wd.num{m})
  +s1 = Mk.At(s, ws, pg, 0n, Nt.Wd.num{g})
  +s2 = Mk.At(s1, w1, pg, 2n, Nt.Wd.num{f})
  +s3 = Mk.At(s2, w2, pg, 3n, Nt.Wd.num{h})
  +s4 = Mk.At(s3, w3, pg, 6n, Nt.Wd.num{k})
  +s5 = Mk.At(s4, w4, pg, 4n, Nt.Wd.num{m})
  (s5, (es, (walk.end(own9, s, y, z, q, b, g, e, f, k, w, h, m, tp, ws, pg, fs, found, hf, cap, be, t8, Ft.below(g, top, cap, gt), iw, hw, eh, tt, em),
    (Ak.step.moves(s, s4, Nt.Wd.flat{w5, pg}, Ak.step.moves(s, s3, Nt.Wd.flat{w4, pg}, Ak.step.moves(s, s2, Nt.Wd.flat{w3, pg}, Ak.step.moves(s, s1, Nt.Wd.flat{w2, pg}, As.moves.with(s, Nt.Wd.flat{w1, pg}))))),
      ((%Equal.sym(Nt.Wd, Nt.State.flat(s5), Nt.Wd.flat{w5, pg}, Ao.flat.with(s4, Nt.Wd.flat{w5, pg})) : A.Flat.is(_, es, max); Me0.end.flat(es, g, f, h, k, m, ws, pg, max, in, eg, gt, Ft.below(k, top, cap, kt), fm, o, bs, low)), (Me0.sub.refl(es), Unit{}))))))

def end.left(+own9: Gv9.Low, +g: Nat, +f: Nat, +k: Nat, +b: Nat, +e: Nat, +y: Rt.Layout, +z: Nat, +q: Nat, +tp: Nat, +s: Nt.State, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +found: Me0.Walk.found(y, z, fs), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())),
  +be: {b == e : Nat}, +t8: Sp.Le(8n, Nat.mul(pg, Nt.Page.words())), +gt: Sp.Le(g, Nat.mul(pg, Nt.Page.words())), +kt: Sp.Le(k, Nat.mul(pg, Nt.Page.words())), +tt: Me0.Top.is(s, tp), +in: A.Dir.in(es, ws), +eg: {A.Dir.end(es) == g : Nat}, +low: Me0.Low(ws, pg, max), +bs: Ab.Bares(es),
  h: Me0.First.word(es, f, Nt.Flat.sets(Nt.Flat.sets(ws, 0n, Nt.Wd.num{g}), 2n, Nt.Wd.num{f}), Nat.mul(pg, Nt.Page.words())), n: Me0.Fit.num(Me0.Left.exp(z, y, tp, g))) -> Me0.Swept(Nil{}, b, es, ws, max, e, s, Walk.run(own9, 1n+q, b, g, e, f, k, s, fs)):
  (+w, (+h0, (iw, (hw, (eh, o))))) = h
  (+m, (em, fm)) = n
  end.word(own9, g, f, k, b, e, w, h0, m, y, z, q, tp, s, es, ws, pg, max, fs, found, hf, cap, be, t8, gt, kt, tt, in, eg, low, bs, iw, hw, eh, o, em, fm)

def walk.nil(+own9: Gv9.Low, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +y: Rt.Layout, +z: Nat, +q: Nat, +tp: Nat, +s: Nt.State, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +found: Me0.Walk.found(y, z, fs), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())),
  +be: {b == e : Nat}, +et: Sp.Le(e, Nat.mul(pg, Nt.Page.words())), +tt: Me0.Top.is(s, tp), +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +ot: Sp.Le(Rt.Layout.old(y), tp), +ft: {Nt.Nat.fits(tp) == True{} : Bool}, h: Me0.Stand(Nil{}, b, g, e, f, k, es, ws, pg, max)) -> Me0.Swept(Nil{}, b, es, ws, max, e, s, Walk.run(own9, 1n+q, b, g, e, f, k, s, fs)):
  ((+in, (+eg, sp)), ((fst, kt), (_, (_, (low, bs))))) = h
  +top = Nat.mul(pg, Nt.Page.words())
  +gt = {K.le.trans(g, b, top, Me0.space.le(g, b, sp), K.le.trans(b, e, top, L.le.eq(b, e, be), et)) : Sp.Le(g, top)}
  +le = {(%Equal.sym(Nat, A.Dir.end(es), g, eg) : Sp.Le(_, top); gt) : Sp.Le(A.Dir.end(es), top)}
  +t8 = {K.le.trans(8n, A.Dir.end(es), top, Am.end.low(es), le) : Sp.Le(8n, top)}
  +ps = {[Am.Put{0n, Nt.Wd.num{g}}, Am.Put{2n, Nt.Wd.num{f}}] : List<&2, Am.Put>}
  end.left(own9, g, f, k, b, e, y, z, q, tp, s, es, ws, pg, max, fs, found, hf, cap, be, t8, gt, kt, tt, in, eg, low, bs,
    Me0.first.word(es, f, Am.Puts(ps, ws), top, cap, t8, le, Am.dir.out(es, ps, ws, (Inl{{==}}, (Inl{{==}}, Unit{})), in), fst), Me0.left.exp(z, fz, y, tp, g, ot, ft, Ft.below(g, top, cap, gt)))

def walk.dead(+own9: Gv9.Low, +x: A.Blk, +rest: List<&2, A.Blk>, +y: Rt.Layout, +z: Nat, +q: Nat, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +c: Nat, +tp: Nat, +s: Nt.State, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +found: Me0.Walk.found(y, z, fs), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())),
  +ec: {Nat.add(A.Blk.size(x), b) == c : Nat}, +ce: Sp.Le(c, e), +fy: Sp.Le(Nat.add(Mk.Group(e), e), Nat.mul(pg, Nt.Page.words())), +tt: Me0.Top.is(s, tp), +nx: {Agp0.Next.run(own9, q, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{c}, s} : Nt.Res},
  +lv: {Li0.Live.run(own9, q, Nat.add(Mk.Group(b), e), Nat.add(Mk.Group(Nat.sub(c, 1n)), e), s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, s} : Nt.Res}, ih: Walk.less(own9, rest, q, c, e, pg, max, tp, fs), +st: Me0.Stand(Con{x, rest}, b, g, e, f, k, es, ws, pg, max), +d: Me0.Dead(ws, e, b, x)) ->
  Me0.Swept(Con{x, rest}, b, es, ws, max, e, s, Walk.run(own9, 1n+q, b, g, e, f, k, s, fs)):
  +two = Agp.size.two(x)
  +lt = {(%ec : Sp.Le(1n+b, _); L.le.right(1n, A.Blk.size(x), b, L.tr(1n, 2n, A.Blk.size(x), {==}, two))) : Sp.Le(1n+b, c)}
  +top = Nat.mul(pg, Nt.Page.words())
  Me0.swept.dead(x, rest, b, es, ws, max, e, s, Walk.run(own9, q, c, g, e, f, k, s, fs), Walk.run(own9, 1n+q, b, g, e, f, k, s, fs), d, +w => r => step.run(own9, s, y, z, q, b, g, e, f, k, c, 0n, top, w, fs, found, cap, lt, ce, fy, nx, lv, step.dead(own9, s, q, b, g, e, f, k, c, w, fs, r)),
    (%Equal.sym(Nat, Nat.add(A.Blk.size(x), b), c, ec) : Me0.Swept(rest, _, es, ws, max, e, s, Walk.run(own9, q, c, g, e, f, k, s, fs)); ih(s, ws, es, g, f, k, hf, tt, (%ec : Me0.Stand(rest, _, g, e, f, k, es, ws, pg, max); Me0.stand.dead(x, rest, b, g, e, f, k, es, ws, pg, max, st)))))

def walk.same(+own9: Gv9.Low, +x: A.Blk, +rest: List<&2, A.Blk>, +y: Rt.Layout, +z: Nat, +q: Nat, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +c: Nat, +tp: Nat, +s: Nt.State, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +found: Me0.Walk.found(y, z, fs), +tb: Agp.Tops(x, b), +b8: Sp.Le(8n, b), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())),
  +ec: {Nat.add(A.Blk.size(x), b) == c : Nat}, +ce: Sp.Le(c, e), +fy: Sp.Le(Nat.add(Mk.Group(e), e), Nat.mul(pg, Nt.Page.words())), +tt: Me0.Top.is(s, tp), +nx: {Agp0.Next.run(own9, q, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{c}, s} : Nt.Res},
  +lv: {Li0.Live.run(own9, q, Nat.add(Mk.Group(b), e), Nat.add(Mk.Group(Nat.sub(c, 1n)), e), s, fs) == Nt.Res.ret{Nt.Wd.num{1n}, s} : Nt.Res}, ih: Walk.less(own9, rest, q, c, e, pg, max, tp, fs), +eg: {A.Dir.end(es) == g : Nat}, +st: Me0.Stand(Con{x, rest}, b, g, e, f, k, es, ws, pg, max), +gb: {g == b : Nat}) ->
  Me0.Swept(Con{x, rest}, b, es, ws, max, e, s, Walk.run(own9, 1n+q, b, g, e, f, k, s, fs)):
  +two = Agp.size.two(x)
  +lt = {(%ec : Sp.Le(1n+b, _); L.le.right(1n, A.Blk.size(x), b, L.tr(1n, 2n, A.Blk.size(x), {==}, two))) : Sp.Le(1n+b, c)}
  +top = Nat.mul(pg, Nt.Page.words())
  +eb = {Equal.trans(Nat, A.Dir.end(es), g, b, eg, gb) : {A.Dir.end(es) == b : Nat}}
  +be = {K.le.trans(1n+b, c, e, lt, ce) : Sp.Le(1n+b, e)}
  +ps = {[Me0.Head.put(x, b)] : List<&2, Am.Put>}
  +ws1 = Am.Puts(ps, ws)
  +f1 = {Nt.Wd.flat{ws1, pg} : Nt.Wd}
  +s1 = Ao.With(s, f1)
  +st1 = Me0.stand.bare(x, rest, b, g, e, f, k, es, ws, pg, max, be, b8, st)
  Me0.swept.put(x, rest, b, es, es, ps, b, 1n+b, ws, max, e, s, s1, Walk.run(own9, q, c, c, e, f, k, s1, fs), Walk.run(own9, 1n+q, b, g, e, f, k, s, fs), ((K.le.refl(b), K.le.refl(1n+b)), Unit{}), be, eb, As.moves.with(s, f1), +xs => h => h,
    +w => r => step.run(own9, s, y, z, q, b, g, e, f, k, c, 1n, top, w, fs, found, cap, lt, ce, fy, nx, lv, step.bare(own9, s, q, b, g, e, f, k, c, x, ws, pg, w, fs, hf, cap, Me0.room.two(x, b, c, e, top, ec, ce, fy), tb, Me0.stand.head(x, rest, b, g, e, f, k, es, ws, pg, max, st), step.same(own9, s1, q, b, g, e, f, k, c, Ab.Head(x, b), w, fs, gb, r))),
    (%Equal.sym(Nat, Nat.add(A.Blk.size(x), b), c, ec) : Me0.Swept(rest, _, Con{Ab.Bare(x), es}, ws1, max, e, s1, Walk.run(own9, q, c, c, e, f, k, s1, fs)); ih(s1, ws1, Con{Ab.Bare(x), es}, c, f, k, Ao.flat.with(s, f1), Me0.top.with(s, f1, tp, tt), (%ec : Me0.Stand(rest, _, _, e, f, k, Con{Ab.Bare(x), es}, ws1, pg, max); Me0.stand.same(x, rest, b, g, e, f, k, es, ws1, pg, max, eb, st1)))))

def walk.gap.of(+own9: Gv9.Low, +x: A.Blk, +rest: List<&2, A.Blk>, +y: Rt.Layout, +z: Nat, +q: Nat, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +c: Nat, +m: Nat, +k2: Nat, +tp: Nat, +s: Nt.State, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +found: Me0.Walk.found(y, z, fs), +tb: Agp.Tops(x, b), +b8: Sp.Le(8n, b), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())),
  +ec: {Nat.add(A.Blk.size(x), b) == c : Nat}, +ce: Sp.Le(c, e), +fy: Sp.Le(Nat.add(Mk.Group(e), e), Nat.mul(pg, Nt.Page.words())), +tt: Me0.Top.is(s, tp), +nx: {Agp0.Next.run(own9, q, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{c}, s} : Nt.Res},
  +lv: {Li0.Live.run(own9, q, Nat.add(Mk.Group(b), e), Nat.add(Mk.Group(Nat.sub(c, 1n)), e), s, fs) == Nt.Res.ret{Nt.Wd.num{1n}, s} : Nt.Res}, ih: Walk.less(own9, rest, q, c, e, pg, max, tp, fs), +eg: {A.Dir.end(es) == g : Nat}, +st: Me0.Stand(Con{x, rest}, b, g, e, f, k, es, ws, pg, max), +eb: {2n+Nat.add(m, g) == b : Nat}, +ek: {Me0.Most.exp(Some{Nt.Wd.num{k}}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{b}, Nt.Wd.adr{g})) == Some{Nt.Wd.num{k2}} : Maybe<&2, Nt.Wd>}, +k2t: Sp.Le(k2, Nat.mul(pg, Nt.Page.words()))) ->
  Me0.Swept(Con{x, rest}, b, es, ws, max, e, s, Walk.run(own9, 1n+q, b, g, e, f, k, s, fs)):
  +two = Agp.size.two(x)
  +lt = {(%ec : Sp.Le(1n+b, _); L.le.right(1n, A.Blk.size(x), b, L.tr(1n, 2n, A.Blk.size(x), {==}, two))) : Sp.Le(1n+b, c)}
  +top = Nat.mul(pg, Nt.Page.words())
  +be = {K.le.trans(b, c, e, K.le.trans(b, 1n+b, c, L.le.up(1n, b), lt), ce) : Sp.Le(b, e)}
  +bt = {K.le.trans(b, e, top, be, K.le.trans(e, Nat.add(Mk.Group(e), e), top, L.le.up(Mk.Group(e), e), fy)) : Sp.Le(b, top)}
  +hp = {Me0.Head.put(x, b) : Am.Put}
  +be1 = {K.le.trans(1n+b, c, e, lt, ce) : Sp.Le(1n+b, e)}
  +ws1 = Am.Puts([hp], ws)
  +f1 = {Nt.Wd.flat{ws1, pg} : Nt.Wd}
  +s0 = Ao.With(s, f1)
  +st1 = Me0.stand.bare(x, rest, b, g, e, f, k, es, ws, pg, max, be1, b8, st)
  +w1 = Nt.Flat.sets(ws1, g, Nt.Wd.num{0n})
  +w2 = Me0.Two(ws1, g, m)
  +s1 = Mk.At(s0, ws1, pg, g, Nt.Wd.num{0n})
  +s2 = Me0.Two.s(s0, ws1, pg, g, m)
  +gb = {L.le.up(2n+m, g) : Sp.Le(g, 2n+Nat.add(m, g))}
  +ins = {((%eb : Sp.Le(g, _); gb), K.le.refl(1n+b)) : Sp.And(Sp.Le(g, b), Sp.Le(1n+b, 1n+b))}
  +e2 = {Equal.trans(Nat, 2n+Nat.add(m, A.Dir.end(es)), 2n+Nat.add(m, g), b, Equal.cong(Nat, Nat, v => 2n+Nat.add(m, v), A.Dir.end(es), g, eg), eb) : {2n+Nat.add(m, A.Dir.end(es)) == b : Nat}}
  +o2 = Walk.run(own9, q, c, c, e, Me0.Pick(f, g), k2, s2, fs)
  Me0.swept.put(x, rest, b, es, Con{A.Gap{m}, es}, Con{hp, Me0.Two.ps(g, m)}, g, 1n+b, ws, max, e, s, s2, o2, Walk.run(own9, 1n+q, b, g, e, f, k, s, fs), (ins, Me0.inside.up(Me0.Two.ps(g, m), g, b, Me0.two.in(g, m, b, eb))), be1, e2, Ak.step.moves(s, s1, Nt.Wd.flat{w2, pg}, Ak.step.moves(s, s0, Nt.Wd.flat{w1, pg}, As.moves.with(s, f1))), +xs => h => Me0.sub.down(xs, A.Gap{m}, es, h),
    +w => r => step.run(own9, s, y, z, q, b, g, e, f, k, c, 1n, top, w, fs, found, cap, lt, ce, fy, nx, lv, step.bare(own9, s, q, b, g, e, f, k, c, x, ws, pg, w, fs, hf, cap, Me0.room.two(x, b, c, e, top, ec, ce, fy), tb, Me0.stand.head(x, rest, b, g, e, f, k, es, ws, pg, max, st), step.gap(own9, s0, q, b, g, e, f, k, k2, c, Ab.Head(x, b), m, ws1, pg, w, fs, Ao.flat.with(s, f1), cap, eb, bt, ek, r))),
    (%Equal.sym(Nat, Nat.add(A.Blk.size(x), b), c, ec) : Me0.Swept(rest, _, Con{Ab.Bare(x), Con{A.Gap{m}, es}}, w2, max, e, s2, o2); ih(s2, w2, Con{Ab.Bare(x), Con{A.Gap{m}, es}}, c, Me0.Pick(f, g), k2, Ao.flat.with(s1, Nt.Wd.flat{w2, pg}), Me0.top.with(s1, Nt.Wd.flat{w2, pg}, tp, Me0.top.with(s0, Nt.Wd.flat{w1, pg}, tp, Me0.top.with(s, f1, tp, tt))),
      (%ec : Me0.Stand(rest, _, _, e, Me0.Pick(f, g), k2, Con{Ab.Bare(x), Con{A.Gap{m}, es}}, w2, pg, max); Me0.stand.gap(x, rest, b, g, e, f, k, k2, m, es, ws1, pg, max, eb, eg, be, k2t, st1)))))

def walk.gap.at(+own9: Gv9.Low, +x: A.Blk, +rest: List<&2, A.Blk>, +y: Rt.Layout, +z: Nat, +q: Nat, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +c: Nat, +m: Nat, +tp: Nat, +s: Nt.State, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +found: Me0.Walk.found(y, z, fs), +tb: Agp.Tops(x, b), +b8: Sp.Le(8n, b), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())),
  +ec: {Nat.add(A.Blk.size(x), b) == c : Nat}, +ce: Sp.Le(c, e), +fy: Sp.Le(Nat.add(Mk.Group(e), e), Nat.mul(pg, Nt.Page.words())), +tt: Me0.Top.is(s, tp), +nx: {Agp0.Next.run(own9, q, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{c}, s} : Nt.Res},
  +lv: {Li0.Live.run(own9, q, Nat.add(Mk.Group(b), e), Nat.add(Mk.Group(Nat.sub(c, 1n)), e), s, fs) == Nt.Res.ret{Nt.Wd.num{1n}, s} : Nt.Res}, ih: Walk.less(own9, rest, q, c, e, pg, max, tp, fs), +eg: {A.Dir.end(es) == g : Nat}, +st: Me0.Stand(Con{x, rest}, b, g, e, f, k, es, ws, pg, max), +eb: {2n+Nat.add(m, g) == b : Nat}, h: Hp.Ex(Nat, k2 => Sp.And({Me0.Most.exp(Some{Nt.Wd.num{k}}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{b}, Nt.Wd.adr{g})) == Some{Nt.Wd.num{k2}} : Maybe<&2, Nt.Wd>}, Sp.Le(k2, Nat.mul(pg, Nt.Page.words()))))) ->
  Me0.Swept(Con{x, rest}, b, es, ws, max, e, s, Walk.run(own9, 1n+q, b, g, e, f, k, s, fs)):
  (+k2, (ek, k2t)) = h
  walk.gap.of(own9, x, rest, y, z, q, b, g, e, f, k, c, m, k2, tp, s, es, ws, pg, max, fs, found, tb, b8, hf, cap, ec, ce, fy, tt, nx, lv, ih, eg, st, eb, ek, k2t)

def walk.gap(+own9: Gv9.Low, +x: A.Blk, +rest: List<&2, A.Blk>, +y: Rt.Layout, +z: Nat, +q: Nat, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +c: Nat, +m: Nat, +tp: Nat, +s: Nt.State, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +found: Me0.Walk.found(y, z, fs), +tb: Agp.Tops(x, b), +b8: Sp.Le(8n, b), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())),
  +ec: {Nat.add(A.Blk.size(x), b) == c : Nat}, +ce: Sp.Le(c, e), +fy: Sp.Le(Nat.add(Mk.Group(e), e), Nat.mul(pg, Nt.Page.words())), +tt: Me0.Top.is(s, tp), +nx: {Agp0.Next.run(own9, q, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{c}, s} : Nt.Res},
  +lv: {Li0.Live.run(own9, q, Nat.add(Mk.Group(b), e), Nat.add(Mk.Group(Nat.sub(c, 1n)), e), s, fs) == Nt.Res.ret{Nt.Wd.num{1n}, s} : Nt.Res}, ih: Walk.less(own9, rest, q, c, e, pg, max, tp, fs), +eg: {A.Dir.end(es) == g : Nat}, +kt: Sp.Le(k, Nat.mul(pg, Nt.Page.words())), +st: Me0.Stand(Con{x, rest}, b, g, e, f, k, es, ws, pg, max), +eb: {2n+Nat.add(m, g) == b : Nat}) ->
  Me0.Swept(Con{x, rest}, b, es, ws, max, e, s, Walk.run(own9, 1n+q, b, g, e, f, k, s, fs)):
  +two = Agp.size.two(x)
  +lt = {(%ec : Sp.Le(1n+b, _); L.le.right(1n, A.Blk.size(x), b, L.tr(1n, 2n, A.Blk.size(x), {==}, two))) : Sp.Le(1n+b, c)}
  +top = Nat.mul(pg, Nt.Page.words())
  +bt = {K.le.trans(b, e, top, K.le.trans(b, c, e, K.le.trans(b, 1n+b, c, L.le.up(1n, b), lt), ce), K.le.trans(e, Nat.add(Mk.Group(e), e), top, L.le.up(Mk.Group(e), e), fy)) : Sp.Le(b, top)}
  +mt = {K.le.trans(2n+m, b, top, L.lin([g, m, b], L.P{L.C{2n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.C{2n}, L.P{L.V{1n}, L.V{0n}}}, L.V{2n}}], (L.le.eq(2n+Nat.add(m, g), b, eb), Unit{}), {==}), bt) : Sp.Le(2n+m, top)}
  walk.gap.at(own9, x, rest, y, z, q, b, g, e, f, k, c, m, tp, s, es, ws, pg, max, fs, found, tb, b8, hf, cap, ec, ce, fy, tt, nx, lv, ih, eg, st, eb,
    Me0.most.exp(Some{Nt.Wd.num{k}}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{b}, Nt.Wd.adr{g}), k, 2n+m, top, {==}, Me0.span.at(b, g, m, eb, Ft.below(2n+m, top, cap, mt)), kt, mt, M.le.or(2n+m, k)))

def walk.live(+own9: Gv9.Low, +x: A.Blk, +rest: List<&2, A.Blk>, +y: Rt.Layout, +z: Nat, +q: Nat, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +c: Nat, +tp: Nat, +s: Nt.State, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +found: Me0.Walk.found(y, z, fs), +tb: Agp.Tops(x, b), +b8: Sp.Le(8n, b), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())),
  +ec: {Nat.add(A.Blk.size(x), b) == c : Nat}, +ce: Sp.Le(c, e), +fy: Sp.Le(Nat.add(Mk.Group(e), e), Nat.mul(pg, Nt.Page.words())), +tt: Me0.Top.is(s, tp), +nx: {Agp0.Next.run(own9, q, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{c}, s} : Nt.Res},
  +lv: {Li0.Live.run(own9, q, Nat.add(Mk.Group(b), e), Nat.add(Mk.Group(Nat.sub(c, 1n)), e), s, fs) == Nt.Res.ret{Nt.Wd.num{1n}, s} : Nt.Res}, ih: Walk.less(own9, rest, q, c, e, pg, max, tp, fs), +eg: {A.Dir.end(es) == g : Nat}, +kt: Sp.Le(k, Nat.mul(pg, Nt.Page.words())), +st: Me0.Stand(Con{x, rest}, b, g, e, f, k, es, ws, pg, max), sp: Me0.Space(g, b)) ->
  Me0.Swept(Con{x, rest}, b, es, ws, max, e, s, Walk.run(own9, 1n+q, b, g, e, f, k, s, fs)):
  match sp:
    case Inl{+gb}:
      walk.same(own9, x, rest, y, z, q, b, g, e, f, k, c, tp, s, es, ws, pg, max, fs, found, tb, b8, hf, cap, ec, ce, fy, tt, nx, lv, ih, eg, st, gb)
    case Inr{Tuple{+m, eb}}:
      walk.gap(own9, x, rest, y, z, q, b, g, e, f, k, c, m, tp, s, es, ws, pg, max, fs, found, tb, b8, hf, cap, ec, ce, fy, tt, nx, lv, ih, eg, kt, st, eb)

def walk.of(+own9: Gv9.Low, +x: A.Blk, +rest: List<&2, A.Blk>, +y: Rt.Layout, +z: Nat, +q: Nat, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +c: Nat, +tp: Nat, +s: Nt.State, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +found: Me0.Walk.found(y, z, fs), +tb: Agp.Tops(x, b), +b8: Sp.Le(8n, b), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())),
  +ec: {Nat.add(A.Blk.size(x), b) == c : Nat}, +ce: Sp.Le(c, e), +fy: Sp.Le(Nat.add(Mk.Group(e), e), Nat.mul(pg, Nt.Page.words())), +tt: Me0.Top.is(s, tp), +nx: {Agp0.Next.run(own9, q, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{c}, s} : Nt.Res}, ih: Walk.less(own9, rest, q, c, e, pg, max, tp, fs), +st: Me0.Stand(Con{x, rest}, b, g, e, f, k, es, ws, pg, max), +eg: {A.Dir.end(es) == g : Nat}, +kt: Sp.Le(k, Nat.mul(pg, Nt.Page.words())), sp: Me0.Space(g, b),
  h: Li.Lives(Me0.Span(b, x), ws, Nat.add(Mk.Group(b), e), s, Li0.Live.run(own9, q, Nat.add(Mk.Group(b), e), Nat.add(Mk.Group(Nat.sub(c, 1n)), e), s, fs))) ->
  Me0.Swept(Con{x, rest}, b, es, ws, max, e, s, Walk.run(own9, 1n+q, b, g, e, f, k, s, fs)):
  match h:
    case Inl{Tuple{lv, d}}:
      walk.dead(own9, x, rest, y, z, q, b, g, e, f, k, c, tp, s, es, ws, pg, max, fs, found, hf, cap, ec, ce, fy, tt, nx, lv, ih, st, d)
    case Inr{lv}:
      walk.live(own9, x, rest, y, z, q, b, g, e, f, k, c, tp, s, es, ws, pg, max, fs, found, tb, b8, hf, cap, ec, ce, fy, tt, nx, lv, ih, eg, kt, st, sp)

def look.at(+own9: Gv9.Low, +n: Nat, +gb: Nat, +gl: Nat, +ge: Nat, +q: Nat, +e: Nat, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +top: Nat, +et: {top == A.Flat.end(Nt.Wd.flat{ws, pg}) : Nat}, +fs: List<&2, Nt.Fun>, +found: Li.Live.found(fs), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), top), +j: Nat, +ej: {Nat.add(n, 1n+j) == q : Nat}, +en: {Nat.add(gb, n) == gl : Nat}, +hl: Sp.Le(gl, ge), +fy: Sp.Le(1n+Nat.add(ge, e), top), bits: Mk.Bits(1n+ge, ws, e)) ->
  Li.Lives(n, ws, Nat.add(gb, e), s, Li0.Live.run(own9, q, Nat.add(gb, e), Nat.add(gl, e), s, fs)):
  %ej : Li.Lives(n, ws, Nat.add(gb, e), s, Li0.Live.run(own9, _, Nat.add(gb, e), Nat.add(gl, e), s, fs))
  Li0.live.run(own9, n, j, Nat.add(gb, e), Nat.add(gl, e), s, Nt.Wd.flat{ws, pg}, fs, found, hf, (%et : Ft.Cap(Sp.Pages.most(), _); cap),
    Equal.trans(Nat, Nat.add(n, Nat.add(gb, e)), Nat.add(Nat.add(gb, n), e), Nat.add(gl, e), L.ring([n, gb, e], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}, {==}, {==}), Equal.cong(Nat, Nat, v => Nat.add(v, e), Nat.add(gb, n), gl, en)),
    (%et : Sp.Le(1n+Nat.add(gl, e), _); K.le.trans(1n+Nat.add(gl, e), 1n+Nat.add(ge, e), top, L.le.right(gl, ge, e, hl), fy)),
    Me0.bits.at(gb, 1n+ge, 1n+n, ws, e, L.lin([gb, n, gl, ge], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.V{3n}}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.F{L.V{2n}, L.V{3n}}], (L.le.eq(Nat.add(gb, n), gl, en), (hl, Unit{})), {==}), bits))

def look.of(+own9: Gv9.Low, +n: Nat, +gb: Nat, +gl: Nat, +ge: Nat, +q: Nat, +e: Nat, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +top: Nat, +et: {top == A.Flat.end(Nt.Wd.flat{ws, pg}) : Nat}, +fs: List<&2, Nt.Fun>, +found: Li.Live.found(fs), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), top), +en: {Nat.add(gb, n) == gl : Nat}, +hl: Sp.Le(gl, ge), +fy: Sp.Le(1n+Nat.add(ge, e), top), +hq: Sp.Le(1n+ge, q), bits: Mk.Bits(1n+ge, ws, e)) ->
  Li.Lives(n, ws, Nat.add(gb, e), s, Li0.Live.run(own9, q, Nat.add(gb, e), Nat.add(gl, e), s, fs)):
  +nl = {L.lin([gb, n, gl, ge], L.V{1n}, L.V{3n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.F{L.V{2n}, L.V{3n}}], (L.le.eq(Nat.add(gb, n), gl, en), (hl, Unit{})), {==}) : Sp.Le(n, ge)}
  +j = Nat.sub(q, 1n+n)
  look.at(own9, n, gb, gl, ge, q, e, s, ws, pg, top, et, fs, found, hf, cap, j, Equal.trans(Nat, Nat.add(n, 1n+j), 1n+Nat.add(n, j), q, L.ring([n, j], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, {==}, {==}), K.le.sub(1n+n, q, K.le.trans(1n+n, 1n+ge, q, nl, hq))), en, hl, fy, bits)

def walk.look(+own9: Gv9.Low, +x: A.Blk, +q: Nat, +b: Nat, +e: Nat, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +top: Nat, +et: {top == A.Flat.end(Nt.Wd.flat{ws, pg}) : Nat}, +fs: List<&2, Nt.Fun>, +found: Li.Live.found(fs), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), top), +ce: Sp.Le(Nat.add(A.Blk.size(x), b), e), +fy: Sp.Le(1n+Nat.add(Mk.Group(e), e), top), +hq: Sp.Le(1n+Mk.Group(e), q), bits: Mk.Bits(1n+Mk.Group(e), ws, e)) ->
  Li.Lives(Me0.Span(b, x), ws, Nat.add(Mk.Group(b), e), s, Li0.Live.run(own9, q, Nat.add(Mk.Group(b), e), Nat.add(Mk.Group(Me0.Last(b, x)), e), s, fs)):
  +c = Nat.add(A.Blk.size(x), b)
  +l = Me0.Last(b, x)
  look.of(own9, Me0.Span(b, x), Mk.Group(b), Mk.Group(l), Mk.Group(e), q, e, s, ws, pg, top, et, fs, found, hf, cap, K.le.sub(Mk.Group(b), Mk.Group(l), Mk.group.up(b, l, Me0.last.ge(b, c, Me0.block.lt(x, b)))), Mk.group.up(l, e, K.le.trans(l, c, e, Me0.sub.one(c), ce)), fy, hq, bits)

def next.of(+own9: Gv9.Low, +x: A.Blk, +q: Nat, +b: Nat, +s: Nt.State, +f: Nt.Wd, +top: Nat, +et: {top == A.Flat.end(f) : Nat}, +fs: List<&2, Nt.Fun>, +found: Agp.Next.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), top), +j: Nat, +hq: {1n+j == q : Nat}, +tp: Agp.Tops(x, b), +is0: Al.Block.is(x, b, Nt.Flat.ws(f), top)) ->
  {Agp0.Next.run(own9, q, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{Nat.add(A.Blk.size(x), b)}, s} : Nt.Res}:
  %hq : {Agp0.Next.run(own9, _, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{Nat.add(A.Blk.size(x), b)}, s} : Nt.Res}
  Agp0.next.run(own9, j, b, x, s, f, fs, found, hf, (%et : Ft.Cap(Sp.Pages.most(), _); cap), tp, (%et : Al.Block.is(x, b, Nt.Flat.ws(f), _); is0))

def walk.next(+own9: Gv9.Low, +x: A.Blk, +q: Nat, +b: Nat, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +top: Nat, +et: {top == A.Flat.end(Nt.Wd.flat{ws, pg}) : Nat}, +fs: List<&2, Nt.Fun>, +found: Agp.Next.found(fs), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), top), +hq: Sp.Le(1n, q), +tp: Agp.Tops(x, b), +is0: Al.Block.is(x, b, ws, top)) ->
  {Agp0.Next.run(own9, q, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{Nat.add(A.Blk.size(x), b)}, s} : Nt.Res}:
  next.of(own9, x, q, b, s, Nt.Wd.flat{ws, pg}, top, et, fs, found, hf, cap, Nat.sub(q, 1n), K.le.sub(1n, q, hq), tp, is0)

def walk.con(+own9: Gv9.Low, +x: A.Blk, +rest: List<&2, A.Blk>, +y: Rt.Layout, +z: Nat, +q: Nat, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +tp: Nat, +s: Nt.State, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +fw: Me0.Walk.found(y, z, fs), found: Me0.Walk.found(y, z, fs), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())),
  +tb: Agp.Tops(x, b), +low: Sp.Le(8n, b), +ue: {Me0.Up.end(rest, Nat.add(A.Blk.size(x), b)) == e : Nat}, +hq: Sp.Le(1n+Mk.Group(e), q), +fy: Sp.Le(1n+Nat.add(Mk.Group(e), e), Nat.mul(pg, Nt.Page.words())), +tt: Me0.Top.is(s, tp), ih: Walk.less(own9, rest, q, Nat.add(A.Blk.size(x), b), e, pg, max, tp, fs), +st: Me0.Stand(Con{x, rest}, b, g, e, f, k, es, ws, pg, max), h: Me0.Stand(Con{x, rest}, b, g, e, f, k, es, ws, pg, max)) ->
  Me0.Swept(Con{x, rest}, b, es, ws, max, e, s, Walk.run(own9, 1n+q, b, g, e, f, k, s, fs)):
  (_, (fn, fl)) = found
  ((_, (eg, sp)), ((_, kt), ((here, _), (bits, _)))) = h
  +c = Nat.add(A.Blk.size(x), b)
  +top = Nat.mul(pg, Nt.Page.words())
  +ce = {(%ue : Sp.Le(c, _); Me0.up.end.le(rest, c)) : Sp.Le(c, e)}
  +fz = {K.le.trans(Nat.add(Mk.Group(e), e), 1n+Nat.add(Mk.Group(e), e), top, L.le.up(1n, Nat.add(Mk.Group(e), e)), fy) : Sp.Le(Nat.add(Mk.Group(e), e), top)}
  +et = {K.le.trans(e, Nat.add(Mk.Group(e), e), top, L.le.up(Mk.Group(e), e), fz) : Sp.Le(e, top)}
  walk.of(own9, x, rest, y, z, q, b, g, e, f, k, c, tp, s, es, ws, pg, max, fs, fw, tb, low, hf, cap, {==}, ce, fz, tt, walk.next(own9, x, q, b, s, ws, pg, top, Me0.flat.end(ws, pg), fs, fn, hf, cap, K.le.trans(1n, 1n+Mk.Group(e), q, K.le.of_zero(Mk.Group(e)), hq), tb, (here, (low, K.le.trans(c, e, top, ce, et)))), ih, st, eg, kt, sp,
    walk.look(own9, x, q, b, e, s, ws, pg, top, Me0.flat.end(ws, pg), fs, fl, hf, cap, ce, fy, hq, bits))

def walk.run(+own9: Gv9.Low, xs: List<&2, A.Blk>, +y: Rt.Layout, +z: Nat, +j: Nat, +b: Nat, +e: Nat, +pg: Nat, +max: Nat, +tp: Nat, +fs: List<&2, Nt.Fun>, +found: Me0.Walk.found(y, z, fs), +cap: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +low: Sp.Le(8n, b), tops: Me0.Up.tops(xs, b), +ue: {Me0.Up.end(xs, b) == e : Nat}, +hj: Sp.Le(1n+Mk.Group(e), j), +fy: Sp.Le(1n+Nat.add(Mk.Group(e), e), Nat.mul(pg, Nt.Page.words())),
  +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +ot: Sp.Le(Rt.Layout.old(y), tp), +ft: {Nt.Nat.fits(tp) == True{} : Bool}, +s: Nt.State, +ws: List<&2, Nt.Wd>, +es: List<&2, A.Blk>, +g: Nat, +f: Nat, +k: Nat, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +tt: Me0.Top.is(s, tp), +st: Me0.Stand(xs, b, g, e, f, k, es, ws, pg, max)) ->
  Me0.Swept(xs, b, es, ws, max, e, s, Walk.run(own9, Nat.add(Me0.Up.len(xs), 1n+j), b, g, e, f, k, s, fs)):
  match xs tops:
    case Nil{} _:
      +top = Nat.mul(pg, Nt.Page.words())
      walk.nil(own9, b, g, e, f, k, y, z, j, tp, s, es, ws, pg, max, fs, found, hf, cap, ue, L.lin([Mk.Group(e), e, top], L.V{1n}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (fy, Unit{}), {==}), tt, fz, ot, ft, st)
    case Con{+x, +rest} Tuple{+tb, +more}:
      +n = Me0.Up.len(rest)
      +c = Nat.add(A.Blk.size(x), b)
      walk.con(own9, x, rest, y, z, Nat.add(n, 1n+j), b, g, e, f, k, tp, s, es, ws, pg, max, fs, found, found, hf, cap, tb, low, ue, L.lin([Mk.Group(e), n, j], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.C{1n}, L.V{2n}}}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}], (hj, Unit{}), {==}), fy, tt,
        +s1 => +ws1 => +es1 => +g1 => +f1 => +k1 => +hf1 => +tt1 => +st1 => walk.run(own9, rest, y, z, j, c, e, pg, max, tp, fs, found, cap, K.le.trans(8n, b, c, low, L.le.up(A.Blk.size(x), b)), more, ue, hj, fy, fz, ot, ft, s1, ws1, es1, g1, f1, k1, hf1, tt1, st1), st, st)
