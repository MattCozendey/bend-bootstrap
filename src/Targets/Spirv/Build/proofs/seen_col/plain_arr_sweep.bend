# arr_sweep.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/arr_sweep.bend as Me0
import ./plain_arr_heal.bend as He0
import ./plain_gc_does.bend as D0
import ../../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/arr_walk.bend as Wa
import ./plain_arr_room.bend as Ar0
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/arr_marks.bend as Mk
import ./plain_arr_marks.bend as Mk0
import ./plain_arr_walk.bend as Wa0
import ../../../../../Compiler/Runtime/proofs/arr_gap.bend as Agp
import ../../../../../Compiler/Runtime/proofs/arr_copy.bend as Ac
import ../../../../../Compiler/Runtime/proofs/arr_dir.bend as Ad
import ../../../../../Compiler/Runtime/proofs/arr_heal.bend as He
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../../Compiler/Runtime/proofs/arr_heap.bend as Ah
import ../../../../../Compiler/Runtime/proofs/arr_mem.bend as Am
import ../../../../../Compiler/Runtime/proofs/arr_state.bend as As
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/arr_push.bend as Au
import ../../../../../Compiler/Runtime/proofs/arr_get.bend as Ag
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/arr_made.bend as Ad2
import ../../../../../Compiler/Runtime/proofs/arr_room.bend as Ar

def Sweep.run(+own9: Gv9.Low, +q: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, q, Nt.Fn.rt{Rt.Rt.tidy.sweep()}, [], s, fs)

def code.full(+own9: Gv9.Low, s: Nt.State, t: Nt.State, +y: Rt.Layout, +z: Nat, +q: Nat, +tp: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>, found: Me0.Sweep.found(y, z, fs), +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +t8: Sp.Le(8n, Nat.mul(pg, Nt.Page.words())), +tt: Wa.Top.is(s, tp),
  +hl: {He0.Heal.run(own9, q, Rt.Layout.old(y), tp, Me0.First(s, ws, pg, z), fs) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}) -> {Sweep.run(own9, 1n+q, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}:
  match s t:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nt.State{+m1, +gs1, +pages1, +max1, +oks1}:
      (code, _) = found
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +t0 = {Nt.State{m1, gs1, pages1, max1, oks1} : Nt.State}
      +old = {Nt.Wd.adr{Rt.Layout.old(y)} : Nt.Wd}
      D0.fun.run(own9, Rt.Fun.tidy.sweep(y, z), q, [], s0, fs, Nt.Res.ret{Nt.Wd.num{0n}, t0}, code, {==},
        (Nt.Wd.num{Ft.Words(z)}, (Me0.First(s0, ws, pg, z), (Ao.mul(Nt.Page.words(), z, fz), (Ao.store(s0, Nt.Wd.flat{ws, pg}, Some{Nt.Wd.adr{4n}}, 4n, Nt.Wd.num{Ft.Words(z)}, hf, {==}, K.le.trans(5n, 8n, Nat.mul(pg, Nt.Page.words()), {==}, t8)),
          ([old, Nt.Wd.adr{tp}], (Nt.Wd.none{}, (t0, (Ao.cons(Some{old}, old, Nt.Wds.cons(Nt.Wds.get(gs, 4n), Some{Nil{}}), [Nt.Wd.adr{tp}], {==}, Ao.cons(Nt.Wds.get(gs, 4n), Nt.Wd.adr{tp}, Some{Nil{}}, Nil{}, tt, {==})), (hl, Inl{({==}, (Nt.Wd.num{0n}, ({==}, {==})))}))))))))), {==})

def code.none(+own9: Gv9.Low, s: Nt.State, t: Nt.State, u: Nt.State, +y: Rt.Layout, +z: Nat, +q: Nat, +tp: Nat, +e: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, found: Me0.Sweep.found(y, z, fs), +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +t8: Sp.Le(8n, Nat.mul(pg, Nt.Page.words())), +tt: Wa.Top.is(s, tp),
  +hl: {He0.Heal.run(own9, q, Rt.Layout.old(y), tp, Me0.First(s, ws, pg, z), fs) == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}, +ht: {Nt.State.flat(t) == f : Nt.Wd}, +in0: Ao.In(f, 0n), +i0: A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{e}), +fe: {Nt.Nat.fits(e) == True{} : Bool}, +fn: {Nt.Nat.fits(Me0.Need(e)) == True{} : Bool},
  +hi: {Ar0.High.run(own9, q, Me0.Need(e), t, fs) == Nt.Res.ret{Nt.Wd.none{}, u} : Nt.Res}) -> {Sweep.run(own9, 1n+q, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, u} : Nt.Res}:
  match s t u:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nt.State{+m1, +gs1, +pages1, +max1, +oks1} Nt.State{+m2, +gs2, +pages2, +max2, +oks2}:
      (code, _) = found
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +t0 = {Nt.State{m1, gs1, pages1, max1, oks1} : Nt.State}
      +u0 = {Nt.State{m2, gs2, pages2, max2, oks2} : Nt.State}
      +old = {Nt.Wd.adr{Rt.Layout.old(y)} : Nt.Wd}
      +ne = Nt.Exp.op.run(Nt.Op.add{}, Mk.Group.exp(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{e})), Some{Nt.Wd.num{1n}})
      D0.fun.run(own9, Rt.Fun.tidy.sweep(y, z), q, [], s0, fs, Nt.Res.ret{Nt.Wd.num{0n}, u0}, code, {==},
        (Nt.Wd.num{Ft.Words(z)}, (Me0.First(s0, ws, pg, z), (Ao.mul(Nt.Page.words(), z, fz), (Ao.store(s0, Nt.Wd.flat{ws, pg}, Some{Nt.Wd.adr{4n}}, 4n, Nt.Wd.num{Ft.Words(z)}, hf, {==}, K.le.trans(5n, 8n, Nat.mul(pg, Nt.Page.words()), {==}, t8)),
          ([old, Nt.Wd.adr{tp}], (Nt.Wd.num{0n}, (t0, (Ao.cons(Some{old}, old, Nt.Wds.cons(Nt.Wds.get(gs, 4n), Some{Nil{}}), [Nt.Wd.adr{tp}], {==}, Ao.cons(Nt.Wds.get(gs, 4n), Nt.Wd.adr{tp}, Some{Nil{}}, Nil{}, tt, {==})), (hl, Inr{({==},
            (Nt.Wd.num{e}, (Ao.fetch(t0, f, Some{Nt.Wd.adr{0n}}, 0n, Nt.Wd.num{e}, ht, {==}, in0, i0),
              ([Nt.Wd.num{Me0.Need(e)}], (Nt.Wd.none{}, (u0, (Ao.cons(ne, Nt.Wd.num{Me0.Need(e)}, Some{Nil{}}, Nil{}, Me0.need.exp(e, fe, fn), {==}), (hi, Inl{({==}, (Nt.Wd.num{0n}, ({==}, {==})))}))))))))}))))))))), {==})

def code.goes(+own9: Gv9.Low, s: Nt.State, t: Nt.State, u: Nt.State, v: Nt.State, w: Nt.State, +y: Rt.Layout, +z: Nat, +q: Nat, +tp: Nat, +e: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +f: Nt.Wd, +f2: Nt.Wd, +o: Nt.Res, +fs: List<&2, Nt.Fun>, found: Me0.Sweep.found(y, z, fs), +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +t8: Sp.Le(8n, Nat.mul(pg, Nt.Page.words())), +tt: Wa.Top.is(s, tp),
  +hl: {He0.Heal.run(own9, q, Rt.Layout.old(y), tp, Me0.First(s, ws, pg, z), fs) == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}, +ht: {Nt.State.flat(t) == f : Nt.Wd}, +in0: Ao.In(f, 0n), +i0: A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{e}), +fe: {Nt.Nat.fits(e) == True{} : Bool}, +fn: {Nt.Nat.fits(Me0.Need(e)) == True{} : Bool},
  +hi: {Ar0.High.run(own9, q, Me0.Need(e), t, fs) == Nt.Res.ret{Nt.Wd.num{e}, u} : Nt.Res}, +hu: {Nt.State.flat(u) == f2 : Nt.Wd}, +in8: Sp.Le(8n, A.Flat.end(f2)), +fa: {Nt.Nat.fits(Nat.add(Me0.Need(e), e)) == True{} : Bool},
  +cl: {Mk0.Clear.run(own9, q, e, Nat.add(Me0.Need(e), e), Me0.Placed(u, f2), fs) == Nt.Res.ret{Nt.Wd.num{0n}, v} : Nt.Res}, +tv: Wa.Top.is(v, tp), +sc: {Mk0.Scan.run(own9, q, Rt.Layout.old(y), tp, e, v, fs) == Nt.Res.ret{Nt.Wd.num{0n}, w} : Nt.Res},
  h: {Wa0.Walk.run(own9, q, 8n, 8n, e, 0n, 0n, w, fs) == o : Nt.Res}) -> {Sweep.run(own9, 1n+q, s, fs) == o : Nt.Res}:
  match s t u v w:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nt.State{+m1, +gs1, +pages1, +max1, +oks1} Nt.State{+m2, +gs2, +pages2, +max2, +oks2} Nt.State{+m3, +gs3, +pages3, +max3, +oks3} Nt.State{+m4, +gs4, +pages4, +max4, +oks4}:
      (code, _) = found
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +t0 = {Nt.State{m1, gs1, pages1, max1, oks1} : Nt.State}
      +u0 = {Nt.State{m2, gs2, pages2, max2, oks2} : Nt.State}
      +v0 = {Nt.State{m3, gs3, pages3, max3, oks3} : Nt.State}
      +w0 = {Nt.State{m4, gs4, pages4, max4, oks4} : Nt.State}
      +we = {Nt.Wd.adr{e} : Nt.Wd}
      +zero = {Nt.Wd.num{0n} : Nt.Wd}
      +g = Ao.Wrote(f2, 2n, zero)
      +g3 = {Nt.Wd.flat{Me0.Ws3(f2), Nt.Flat.pages(f2)} : Nt.Wd}
      +u1 = Ao.With(u0, g)
      +u3 = Agp.Named.s(u0, f2, 0n, 0n)
      +ae = {Ao.plus(0n, e, e, K.add.zero(e), fe) : {Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{e}) == Some{we} : Maybe<&2, Nt.Wd>}}
      +xe = Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{e})
      +ne = Nt.Exp.op.run(Nt.Op.add{}, Mk.Group.exp(xe), Some{Nt.Wd.num{1n}})
      +en = Me0.need.exp(e, fe, fn)
      +c = Nat.add(Me0.Need(e), e)
      +old = {Nt.Wd.adr{Rt.Layout.old(y)} : Nt.Wd}
      D0.fun.run(own9, Rt.Fun.tidy.sweep(y, z), q, [], s0, fs, o, code, {==},
        (Nt.Wd.num{Ft.Words(z)}, (Me0.First(s0, ws, pg, z), (Ao.mul(Nt.Page.words(), z, fz), (Ao.store(s0, Nt.Wd.flat{ws, pg}, Some{Nt.Wd.adr{4n}}, 4n, Nt.Wd.num{Ft.Words(z)}, hf, {==}, K.le.trans(5n, 8n, Nat.mul(pg, Nt.Page.words()), {==}, t8)),
          ([old, Nt.Wd.adr{tp}], (zero, (t0, (Ao.cons(Some{old}, old, Nt.Wds.cons(Nt.Wds.get(gs, 4n), Some{Nil{}}), [Nt.Wd.adr{tp}], {==}, Ao.cons(Nt.Wds.get(gs, 4n), Nt.Wd.adr{tp}, Some{Nil{}}, Nil{}, tt, {==})), (hl, Inr{({==},
            (Nt.Wd.num{e}, (Ao.fetch(t0, f, Some{Nt.Wd.adr{0n}}, 0n, Nt.Wd.num{e}, ht, {==}, in0, i0),
              ([Nt.Wd.num{Me0.Need(e)}], (Nt.Wd.num{e}, (u0, (Ao.cons(ne, Nt.Wd.num{Me0.Need(e)}, Some{Nil{}}, Nil{}, en, {==}), (hi, Inr{({==},
                (zero, (u1, ({==}, (Ao.store(u0, f2, Some{Nt.Wd.adr{2n}}, 2n, zero, hu, {==}, K.le.trans(3n, 8n, A.Flat.end(f2), {==}, in8)),
                (zero, (u3, ({==}, (Ao.store(u1, g, Some{Nt.Wd.adr{3n}}, 3n, zero, Ao.flat.with(u0, g), {==}, K.le.trans(4n, 8n, A.Flat.end(f2), {==}, in8)),
                (zero, (Me0.Placed(u0, f2), ({==}, (Ao.store(u3, g3, Some{Nt.Wd.adr{5n}}, 5n, zero, Ao.flat.with(u1, g3), {==}, K.le.trans(6n, 8n, A.Flat.end(f2), {==}, in8)),
                  ([we, Nt.Wd.adr{c}], (zero, (v0, (Ao.cons(xe, we, Nt.Wds.cons(Nt.Exp.op.run(Nt.Op.plus{}, xe, ne), Some{Nil{}}), [Nt.Wd.adr{c}], ae,
                      Ao.cons(Nt.Exp.op.run(Nt.Op.plus{}, xe, ne), Nt.Wd.adr{c}, Some{Nil{}}, Nil{}, Ao.op.at(Nt.Op.plus{}, xe, ne, we, Nt.Wd.num{Me0.Need(e)}, Some{Nt.Wd.adr{c}}, ae, en, Ao.plus(e, Me0.Need(e), c, {==}, fa)), {==})), (cl,
                    ([old, Nt.Wd.adr{tp}, we], (zero, (w0, (Ao.cons(Some{old}, old, Nt.Wds.cons(Nt.Wds.get(gs3, 4n), Nt.Wds.cons(xe, Some{Nil{}})), [Nt.Wd.adr{tp}, we], {==},
                        Ao.cons(Nt.Wds.get(gs3, 4n), Nt.Wd.adr{tp}, Nt.Wds.cons(xe, Some{Nil{}}), [we], tv, Ao.cons(xe, we, Some{Nil{}}, Nil{}, ae, {==}))), (sc,
                      ([Nt.Wd.adr{8n}, Nt.Wd.adr{8n}, we, zero, zero],
                        (Ao.cons(Some{Nt.Wd.adr{8n}}, Nt.Wd.adr{8n}, Nt.Wds.cons(Some{Nt.Wd.adr{8n}}, Nt.Wds.cons(xe, Some{[zero, zero]})), [Nt.Wd.adr{8n}, we, zero, zero], {==},
                          Ao.cons(Some{Nt.Wd.adr{8n}}, Nt.Wd.adr{8n}, Nt.Wds.cons(xe, Some{[zero, zero]}), [we, zero, zero], {==}, Ao.cons(xe, we, Some{[zero, zero]}, [zero, zero], ae, {==}))), h)))))))))))))))))))))))))}))))))))}))))))))), {==})

def clear.at(+own9: Gv9.Low, +n: Nat, +q: Nat, +j: Nat, +ej: {Nat.add(n, 1n+j) == q : Nat}, +x: Nat, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>, +found: Mk.Clear.found(fs), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +hi: Sp.Le(Nat.add(n, x), Nat.mul(pg, Nt.Page.words()))) ->
  Mk.Cleared(n, x, ws, pg, s, Mk0.Clear.run(own9, q, x, Nat.add(n, x), s, fs)):
  %ej : Mk.Cleared(n, x, ws, pg, s, Mk0.Clear.run(own9, _, x, Nat.add(n, x), s, fs))
  Mk0.clear.run(own9, n, j, x, Nat.add(n, x), s, ws, pg, fs, found, hf, c, {==}, hi)

def walk.at(+own9: Gv9.Low, +xs: List<&2, A.Blk>, +q: Nat, +j: Nat, +ej: {Nat.add(Wa.Up.len(xs), 1n+j) == q : Nat}, +y: Rt.Layout, +z: Nat, +e: Nat, +pg: Nat, +max: Nat, +tp: Nat, +fs: List<&2, Nt.Fun>, +found: Wa.Walk.found(y, z, fs), +cap: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +ue: {Wa.Up.end(xs, 8n) == e : Nat}, +hj: Sp.Le(1n+Mk.Group(e), j), +fy: Sp.Le(Nat.add(Me0.Need(e), e), Nat.mul(pg, Nt.Page.words())),
  +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +ot: Sp.Le(Rt.Layout.old(y), tp), +ft: {Nt.Nat.fits(tp) == True{} : Bool}, +s: Nt.State, +ws: List<&2, Nt.Wd>, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +tt: Wa.Top.is(s, tp), +tops: Wa.Up.tops(xs, 8n), +st: Wa.Stand(xs, 8n, 8n, e, 0n, 0n, Nil{}, ws, pg, max)) ->
  Wa.Swept(xs, 8n, Nil{}, ws, max, e, s, Wa0.Walk.run(own9, q, 8n, 8n, e, 0n, 0n, s, fs)):
  %ej : Wa.Swept(xs, 8n, Nil{}, ws, max, e, s, Wa0.Walk.run(own9, _, 8n, 8n, e, 0n, 0n, s, fs))
  Wa0.walk.run(own9, xs, y, z, j, 8n, e, pg, max, tp, fs, found, cap, {==}, tops, ue, hj, fy, fz, ot, ft, s, ws, Nil{}, 8n, 0n, 0n, hf, tt, st)

def heal.at(+own9: Gv9.Low, +vs: List<&2, Nt.Wd>, +ds: List<&2, A.Blk>, +q: Nat, +j: Nat, +ej: {Nat.add(M.len(vs), 1n+j) == q : Nat}, +o: Nat, +y: Nat, +pages: Nat, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: He.Heal.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +cy: Ft.Cap(Sp.Pages.most(), Nat.mul(pages, Nt.Page.words())), +hy: Sp.Le(y, Nat.mul(pages, Nt.Page.words())), +steps: Sp.Le(Ac.Steps(max), j),
  +fines: He.Fines(ds, vs), +h: He.Heaps(vs, o, y, pages, max, ds, s), +low9: Sp.Le(Gv9.Lo(own9), 2n+o), +fr9: Gv9.Till(own9, 2n+o, y)) -> He.Healed(ds, ds, vs, o, y, max, s, He0.Heal.run(own9, q, 2n+o, y, s, fs)):
  %ej : He.Healed(ds, ds, vs, o, y, max, s, He0.Heal.run(own9, _, 2n+o, y, s, fs))
  He0.heal.run(own9, vs, ds, ds, j, o, y, pages, max, s, fs, found, hm, cy, hy, steps, Ad.stay.after(ds, ds, Ad.stay.refl(ds)), fines, h, low9, fr9)

def scan.at(+own9: Gv9.Low, +vs: List<&2, Nt.Wd>, +q: Nat, +j: Nat, +ej: {Nat.add(M.len(vs), 1n+j) == q : Nat}, +o: Nat, +y: Nat, +e: Nat, +pg: Nat, +pages: Nat, +fs: List<&2, Nt.Fun>, +found: Mk.Scan.found(fs), +c: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +cy: Ft.Cap(Sp.Pages.most(), Nat.mul(pages, Nt.Page.words())),
  +hy: Sp.Le(y, Nat.mul(pages, Nt.Page.words())), +hi: Sp.Le(Nat.add(Me0.Need(e), e), Nat.mul(pg, Nt.Page.words())), +s: Nt.State, +ws: List<&2, Nt.Wd>, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +h: Mk.Scans(vs, 2n+o, y, e, ws, s, pages), +low9: Sp.Le(Gv9.Lo(own9), 2n+o), +fr9: Gv9.Till(own9, 2n+o, y)) ->
  Mk.Scanned(vs, o, y, e, Me0.Need(e), ws, pg, s, Mk0.Scan.run(own9, q, 2n+o, y, e, s, fs)):
  %ej : Mk.Scanned(vs, o, y, e, Me0.Need(e), ws, pg, s, Mk0.Scan.run(own9, _, 2n+o, y, e, s, fs))
  Mk0.scan.run(own9, vs, j, o, y, e, Me0.Need(e), pg, pages, fs, found, c, cy, hy, K.le.refl(Me0.Need(e)), hi, s, ws, hf, h, low9, fr9)

def Marked(+own9: Gv9.Low, +q: Nat, +o: Nat, +e: Nat, +tp: Nat, +vs: List<&2, Nt.Wd>, +t2: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(List<&2, Am.Put>, ps => Hp.Ex(Nt.State, v => Hp.Ex(Nt.State, w => Hp.Ex(List<&2, Nt.Wd>, ns => Sp.And({Mk0.Clear.run(own9, q, e, Nat.add(Me0.Need(e), e), t2, fs) == Nt.Res.ret{Nt.Wd.num{0n}, v} : Nt.Res}, Sp.And({Mk0.Scan.run(own9, q, 2n+o, tp, e, v, fs) == Nt.Res.ret{Nt.Wd.num{0n}, w} : Nt.Res},
    Sp.And(As.Moves(t2, v), Sp.And(Ah.Shift(o, tp, t2, w), Sp.And({Nt.State.flat(w) == Nt.Wd.flat{Am.Puts(ps, ws), pg} : Nt.Wd}, Sp.And(Am.Out(ps, 0n, e), Sp.And(Mk.Bits(Me0.Need(e), Am.Puts(ps, ws), e), Sp.And({Hp.Mem.words(M.len(vs), Sp.State.mem(w), 2n+o) == ns : List<&2, Nt.Wd>}, Mk.Words.noted(vs, ns, Am.Puts(ps, ws), e)))))))))))))

def marked.scan(+own9: Gv9.Low, +q: Nat, +o: Nat, +e: Nat, +tp: Nat, +vs: List<&2, Nt.Wd>, +t2: Nt.State, +u: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +ps: List<&2, Am.Put>, +fs: List<&2, Nt.Fun>, +cl: {Mk0.Clear.run(own9, q, e, Nat.add(Me0.Need(e), e), t2, fs) == Nt.Res.ret{Nt.Wd.num{0n}, u} : Nt.Res}, +mv: As.Moves(t2, u), +out: Am.Out(ps, 0n, e), +bits: Mk.Bits(Me0.Need(e), Am.Puts(ps, ws), e),
  h: Mk.Scanned(vs, o, tp, e, Me0.Need(e), Am.Puts(ps, ws), pg, u, Mk0.Scan.run(own9, q, 2n+o, tp, e, u, fs))) -> Marked(own9, q, o, e, tp, vs, t2, ws, pg, fs):
  (+qs, (+v, (+ns, (er, (+sh, (fl, (+ones, (wd, noted)))))))) = h
  +w1 = Am.Puts(ps, ws)
  +rs = Au.Then(ps, qs)
  +eq = {Equal.sym(List<&2, Nt.Wd>, Am.Puts(rs, ws), Am.Puts(qs, w1), Au.then.puts(ps, qs, ws)) : {Am.Puts(qs, w1) == Am.Puts(rs, ws) : List<&2, Nt.Wd>}}
  (rs, (u, (v, (ns, (cl, (er, (mv, (Ah.shift.trans(o, tp, t2, u, v, Ah.shift.of(o, tp, t2, u, mv), sh), ((%eq : {Nt.State.flat(v) == Nt.Wd.flat{_, pg} : Nt.Wd}; fl), (Me0.out.app(ps, qs, 0n, e, out, Mk.ones.out(qs, e, Nat.add(Me0.Need(e), e), ones)),
    ((%eq : Mk.Bits(Me0.Need(e), _, e); Mk.ones.bits(qs, Me0.Need(e), w1, e, e, Nat.add(Me0.Need(e), e), ones, bits)), (wd, (%eq : Mk.Words.noted(vs, ns, _, e); noted)))))))))))))

def sweep.walk(+own9: Gv9.Low, +y: Rt.Layout, +z: Nat, +q: Nat, +o: Nat, +tp: Nat, +max: Nat, +d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +us: List<&2, Nt.Wd>, +ns: List<&2, Nt.Wd>, +s: Nt.State, +f: Nt.Wd, +ps: List<&2, Am.Put>, +w: Nt.State, +x: Nt.Res, +fs: List<&2, Nt.Fun>, +found: Wa.Walk.found(y, z, fs),
  +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +ot: Sp.Le(Rt.Layout.old(y), tp), +ft: {Nt.Nat.fits(tp) == True{} : Bool}, sizes: Me0.Sizes(ds, f, q), +sh: Ah.Shift(o, tp, s, w), +hf: {Nt.State.flat(w) == Nt.Wd.flat{Am.Puts(ps, Me0.Ws5(f)), Nt.Flat.pages(f)} : Nt.Wd}, +tt: Wa.Top.is(w, tp), +rd: Ag.Reads(ds, f), +in: A.Dir.in(ds, Me0.Ws5(f)), +low: Wa.Low(Me0.Ws5(f), Nt.Flat.pages(f), max), +out: Am.Out(ps, 0n, A.Dir.end(ds)), +bits: Mk.Bits(Me0.Need(A.Dir.end(ds)), Am.Puts(ps, Me0.Ws5(f)), A.Dir.end(ds)),
  +tops: He.Tops(d0, ds, vs, us), +noted: Mk.Words.noted(us, ns, Am.Puts(ps, Me0.Ws5(f)), A.Dir.end(ds)), +wd: {Hp.Mem.words(M.len(us), Sp.State.mem(w), 2n+o) == ns : List<&2, Nt.Wd>}, up: @+r: Nt.Res -> {Wa0.Walk.run(own9, q, 8n, 8n, A.Dir.end(ds), 0n, 0n, w, fs) == r : Nt.Res} -> {x == r : Nt.Res}) -> Me0.Tidied(d0, vs, o, tp, max, s, x):
  (+room, (+c, hq0)) = sizes
  +hq = {hq0 : Sp.Le(4n+Nat.add(A.Dir.end(ds), A.Dir.end(ds)), q)}
  +e = A.Dir.end(ds)
  +xs = Me0.Ups(ds, Nil{})
  +n = Wa.Up.len(xs)
  +m = Wa.Up.len(ds)
  +em = {Equal.trans(Nat, n, Nat.add(m, 0n), m, Me0.ups.len(ds, Nil{}), K.add.zero(m)) : {n == m : Nat}}
  +hm = {Me0.len.end(ds) : Sp.Le(Nat.add(m, m), e)}
  +nq = {(%Equal.sym(Nat, n, m, em) : Sp.Le(1n+_, q); L.lin([m, e, q], L.P{L.C{1n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.V{0n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.C{4n}, L.P{L.V{1n}, L.V{1n}}}, L.V{2n}}], (hm, (hq, Unit{})), {==})) : Sp.Le(1n+n, q)}
  +ej = Me0.fuel(n, q, nq)
  +ws5 = Am.Puts(ps, Me0.Ws5(f))
  +pg = Nt.Flat.pages(f)
  Me0.swept.tidied(d0, ds, vs, us, ns, o, tp, max, s, w, f, ws5, Wa0.Walk.run(own9, q, 8n, 8n, e, 0n, 0n, w, fs), x, rd, Am.dir.out(ds, ps, Me0.Ws5(f), Am.out.less(ps, 0n, e, 8n, e, {==}, K.le.refl(e), out), in), tops, noted, sh, wd, up,
    walk.at(own9, xs, q, Nat.sub(q, 1n+n), ej, y, z, e, pg, max, tp, fs, found, Me0.cap.mul(Sp.Pages.most(), f, c), Me0.ups.end(ds, Nil{}), Me0.walk.steps(n, m, Mk.Group(e), e, q, Nat.sub(q, 1n+n), ej, em, hm, Me0.group.le(e), hq), room, fz, ot, ft, w, ws5, hf, tt, Me0.ups.tops(ds, Nil{}, ds, f, rd, Wa.sub.refl(ds), Unit{}), Me0.stand.of(ds, e, ps, Me0.Ws5(f), pg, max, {==}, in, low, out, bits)))

def marked.clear(+own9: Gv9.Low, +d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +us: List<&2, Nt.Wd>, +q: Nat, +o: Nat, +tp: Nat, +pages: Nat, +max: Nat, +f: Nt.Wd, +u: Nt.State, +t2: Nt.State, +fs: List<&2, Nt.Fun>, +found: Mk.Scan.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +flat: A.Flat.is(f, ds, max), +rd: Ag.Reads(ds, f), +in: A.Dir.in(ds, Me0.Ws5(f)), +sizes: Me0.Sizes(ds, f, q), +tops: He.Tops(d0, ds, vs, us), +ready: Me0.Marks.ready(q, o, tp, pages, us, u), +mt: As.Moves(u, t2),
  h: Mk.Cleared(Me0.Need(A.Dir.end(ds)), A.Dir.end(ds), Me0.Ws5(f), Nt.Flat.pages(f), t2, Mk0.Clear.run(own9, q, A.Dir.end(ds), Nat.add(Me0.Need(A.Dir.end(ds)), A.Dir.end(ds)), t2, fs)), +low9: Sp.Le(Gv9.Lo(own9), 2n+o), +fr9: Gv9.Till(own9, 2n+o, tp)) -> Marked(own9, q, o, A.Dir.end(ds), tp, us, t2, Me0.Ws5(f), Nt.Flat.pages(f), fs):
  (room, (c, _)) = sizes
  (same, (ey, (ep, (pp, (+hy, hq))))) = ready
  (+ps, (+v, ((er, (+mv, fl)), (+out, bits)))) = h
  +e = A.Dir.end(ds)
  +ws = Am.Puts(ps, Me0.Ws5(f))
  marked.scan(own9, q, o, e, tp, us, t2, v, Me0.Ws5(f), Nt.Flat.pages(f), ps, fs, er, mv, out, bits,
    scan.at(own9, us, q, Nat.sub(q, 1n+M.len(us)), Me0.fuel(M.len(us), q, hq), o, tp, e, Nt.Flat.pages(f), pages, fs, found, Me0.cap.mul(Sp.Pages.most(), f, c), pp, hy, room, v, ws, fl,
      Me0.scans.of(us, o, tp, e, ws, u, v, pages, As.moves.trans(u, t2, v, mt, mv), same, ey, ep, Me0.tops.ok(d0, ds, f, max, hm, flat, ws, rd, Am.dir.out(ds, ps, Me0.Ws5(f), Am.out.less(ps, 0n, e, 8n, e, {==}, K.le.refl(e), out), in), vs, us, tops)), low9, fr9))

def sweep.end(+own9: Gv9.Low, +y: Rt.Layout, +z: Nat, +q: Nat, +o: Nat, +tp: Nat, +max: Nat, +d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +us: List<&2, Nt.Wd>, +s: Nt.State, +u: Nt.State, +x: Nt.Res, +fs: List<&2, Nt.Fun>, +fw: Wa.Walk.found(y, z, fs), +sizes: Me0.Sizes(ds, Nt.State.flat(u), q), +tops: He.Tops(d0, ds, vs, us), +sh: Ah.Shift(o, tp, s, u), +tt: Wa.Top.is(u, tp),
  +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +ot: Sp.Le(Rt.Layout.old(y), tp), +ft: {Nt.Nat.fits(tp) == True{} : Bool}, +rd: Ag.Reads(ds, Nt.State.flat(u)), +in: A.Dir.in(ds, Me0.Ws5(Nt.State.flat(u))), +low: Wa.Low(Me0.Ws5(Nt.State.flat(u)), Nt.Flat.pages(Nt.State.flat(u)), max), +mt: As.Moves(u, Me0.Placed(u, Nt.State.flat(u))),
  up: @+v: Nt.State -> @+w: Nt.State -> @+r: Nt.Res -> {Mk0.Clear.run(own9, q, A.Dir.end(ds), Nat.add(Me0.Need(A.Dir.end(ds)), A.Dir.end(ds)), Me0.Placed(u, Nt.State.flat(u)), fs) == Nt.Res.ret{Nt.Wd.num{0n}, v} : Nt.Res} -> Wa.Top.is(v, tp) -> {Mk0.Scan.run(own9, q, 2n+o, tp, A.Dir.end(ds), v, fs) == Nt.Res.ret{Nt.Wd.num{0n}, w} : Nt.Res} -> {Wa0.Walk.run(own9, q, 8n, 8n, A.Dir.end(ds), 0n, 0n, w, fs) == r : Nt.Res} -> {x == r : Nt.Res},
  h: Marked(own9, q, o, A.Dir.end(ds), tp, us, Me0.Placed(u, Nt.State.flat(u)), Me0.Ws5(Nt.State.flat(u)), Nt.Flat.pages(Nt.State.flat(u)), fs)) -> Me0.Tidied(d0, vs, o, tp, max, s, x):
  (+ps, (+v, (+w, (+ns, (+cl, (+sc, (+mv, (+sw, (fl, (out, (bits, (wd, noted)))))))))))) = h
  +t2 = Me0.Placed(u, Nt.State.flat(u))
  +uw = {Ah.shift.trans(o, tp, u, t2, w, Ah.shift.of(o, tp, u, t2, mt), sw) : Ah.Shift(o, tp, u, w)}
  sweep.walk(own9, y, z, q, o, tp, max, d0, ds, vs, us, ns, s, Nt.State.flat(u), ps, w, x, fs, fw, fz, ot, ft, sizes, Ah.shift.trans(o, tp, s, u, w, sh, uw), fl, Me0.top.shift(o, u, w, tp, uw, tt), rd, in, low, out, bits, tops, noted, wd, +r => e => up(v, w, r, cl, Me0.top.moves(u, v, tp, As.moves.trans(u, t2, v, mt, mv), tt), sc, e))

def sweep.marks(+own9: Gv9.Low, +y: Rt.Layout, +z: Nat, +q: Nat, +o: Nat, +tp: Nat, +pages: Nat, +max: Nat, +d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +us: List<&2, Nt.Wd>, +s: Nt.State, +u: Nt.State, +x: Nt.Res, +fs: List<&2, Nt.Fun>, found: Me0.Sweep.found(y, z, fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +flat: A.Flat.is(Nt.State.flat(u), ds, max), +sizes: Me0.Sizes(ds, Nt.State.flat(u), q), +tops: He.Tops(d0, ds, vs, us), +ready: Me0.Marks.ready(q, o, tp, pages, us, u), +sh: Ah.Shift(o, tp, s, u), +tt: Wa.Top.is(u, tp),
  +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +ot: Sp.Le(Rt.Layout.old(y), tp), +ft: {Nt.Nat.fits(tp) == True{} : Bool},
  up: @+v: Nt.State -> @+w: Nt.State -> @+r: Nt.Res -> {Mk0.Clear.run(own9, q, A.Dir.end(ds), Nat.add(Me0.Need(A.Dir.end(ds)), A.Dir.end(ds)), Me0.Placed(u, Nt.State.flat(u)), fs) == Nt.Res.ret{Nt.Wd.num{0n}, v} : Nt.Res} -> Wa.Top.is(v, tp) -> {Mk0.Scan.run(own9, q, 2n+o, tp, A.Dir.end(ds), v, fs) == Nt.Res.ret{Nt.Wd.num{0n}, w} : Nt.Res} -> {Wa0.Walk.run(own9, q, 8n, 8n, A.Dir.end(ds), 0n, 0n, w, fs) == r : Nt.Res} -> {x == r : Nt.Res}, +low9: Sp.Le(Gv9.Lo(own9), 2n+o), +fr9: Gv9.Till(own9, 2n+o, tp)) -> Me0.Tidied(d0, vs, o, tp, max, s, x):
  (_, (_, (_, (fc, (fsc, fw))))) = found
  (+room, (+c, +hq0)) = sizes
  +f = Nt.State.flat(u)
  +e = A.Dir.end(ds)
  +t2 = Me0.Placed(u, f)
  +pg = Nt.Flat.pages(f)
  +is3 = {Me0.two.empty(f, ds, max, flat) : A.Flat.is(Nt.Wd.flat{Me0.Ws3(f), pg}, ds, max)}
  +in = {Me0.dir.five(f, ds, Me0.dir.of(Nt.Wd.flat{Me0.Ws3(f), pg}, ds, max, is3)) : A.Dir.in(ds, Me0.Ws5(f))}
  +rd = {Ag.flat.reads(ds, f, max, c, flat) : Ag.Reads(ds, f)}
  +mt = Me0.placed.moves(u, f)
  +ge = {Me0.need.steps(Mk.Group(e), e, Me0.group.le(e)) : Sp.Le(1n+Me0.Need(e), 4n+Nat.add(e, e))}
  +nq = {K.le.trans(1n+Me0.Need(e), 4n+Nat.add(e, e), q, ge, hq0) : Sp.Le(1n+Me0.Need(e), q)}
  +mk = marked.clear(own9, d0, ds, vs, us, q, o, tp, pages, max, f, u, t2, fs, fsc, hm, flat, rd, in, sizes, tops, ready, mt,
    clear.at(own9, Me0.Need(e), q, Nat.sub(q, 1n+Me0.Need(e)), Me0.fuel(Me0.Need(e), q, nq), e, t2, Me0.Ws5(f), pg, fs, fc, Ao.flat.with(Agp.Named.s(u, f, 0n, 0n), Nt.Wd.flat{Me0.Ws5(f), pg}), Me0.cap.mul(Sp.Pages.most(), f, c), room), low9, fr9)
  sweep.end(own9, y, z, q, o, tp, max, d0, ds, vs, us, s, u, x, fs, fw, sizes, tops, sh, tt, fz, ot, ft, rd, in, Me0.low.five(f, ds, max, is3), mt, up, mk)

def sweep.high(+own9: Gv9.Low, +y: Rt.Layout, +z: Nat, +q: Nat, +o: Nat, +tp: Nat, +pages: Nat, +max: Nat, +d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +us: List<&2, Nt.Wd>, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +t: Nt.State, +fs: List<&2, Nt.Fun>, +found: Me0.Sweep.found(y, z, fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +steps: Sp.Le(Ac.Steps(max), q),
  +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +ot: Sp.Le(Rt.Layout.old(y), tp), +ft: {Nt.Nat.fits(tp) == True{} : Bool}, +eo: {2n+o == Rt.Layout.old(y) : Nat}, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +t8: Sp.Le(8n, Nat.mul(pg, Nt.Page.words())), +tt: Wa.Top.is(s, tp),
  +hl: {He0.Heal.run(own9, q, Rt.Layout.old(y), tp, Me0.First(s, ws, pg, z), fs) == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}, +i1: A.Is(Nt.Flat.ws(Nt.State.flat(t)), 0n, Nt.Wd.num{A.Dir.end(ds)}), +tops: He.Tops(d0, ds, vs, us), +ready: Me0.Marks.ready(q, o, tp, pages, us, t), +sh: Ah.Shift(o, tp, s, t),
  +et: Sp.Le(A.Dir.end(ds), A.Flat.end(Nt.State.flat(t))), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(t))), +nt: Sp.Le(Me0.Need(A.Dir.end(ds)), A.Flat.end(Nt.State.flat(t))), h: Ar.High.got(ds, max, Me0.Need(A.Dir.end(ds)), t, Ar0.High.run(own9, q, Me0.Need(A.Dir.end(ds)), t, fs)), +low9: Sp.Le(Gv9.Lo(own9), 2n+o), +fr9: Gv9.Till(own9, 2n+o, tp)) -> Me0.Tidied(d0, vs, o, tp, max, s, Sweep.run(own9, 1n+q, s, fs)):
  match h:
    case Tuple{+w, Tuple{+u, Tuple{er, Tuple{+mv, Tuple{is0, Inl{no}}}}}}:
      +e = A.Dir.end(ds)
      +f = Nt.State.flat(t)
      (u, (ds, (us, (code.none(own9, s, t, u, y, z, q, tp, e, ws, pg, f, fs, found, fz, hf, t8, tt, hl, {==}, K.le.trans(1n, e, A.Flat.end(f), K.le.trans(1n, 8n, e, {==}, Am.end.low(ds)), et), i1, Ft.below(e, A.Flat.end(f), c, et), Ft.below(Me0.Need(e), A.Flat.end(f), c, nt), (%no : {Ar0.High.run(own9, q, Me0.Need(e), t, fs) == Nt.Res.ret{_, u} : Nt.Res}; er)),
        (Ah.shift.trans(o, tp, s, t, u, sh, Ah.shift.of(o, tp, t, u, mv)), (is0, ((%Equal.sym(Nat, M.len(vs), M.len(us), Me0.tops.len(d0, ds, vs, us, tops)) : {Hp.Mem.words(_, Sp.State.mem(u), 2n+o) == us : List<&2, Nt.Wd>}; Me0.ready.words(q, o, tp, pages, us, u, Me0.ready.moves(q, o, tp, pages, us, t, u, mv, ready))), Me0.tops.sames(d0, ds, vs, us, tops))))))))
    case Tuple{+w, Tuple{+u, Tuple{er, Tuple{+mv, Tuple{+is0, Inr{Tuple{yes, room0}}}}}}}:
      +room = {room0 : Sp.Le(Nat.add(Me0.Need(A.Dir.end(ds)), A.Dir.end(ds)), A.Flat.end(Nt.State.flat(u)))}
      +e = A.Dir.end(ds)
      +f = Nt.State.flat(t)
      +f2 = Nt.State.flat(u)
      +c2 = {As.flat.cap(f2, ds, max, hm, is0) : Ft.Cap(Sp.Pages.most(), A.Flat.end(f2))}
      +et2 = {Ar.flat.end(f2, ds, max, is0) : Sp.Le(e, A.Flat.end(f2))}
      +hq = {L.lin([e, A.Flat.end(f2), Ad2.Most(max), q], L.P{L.C{4n}, L.P{L.V{0n}, L.V{0n}}}, L.V{3n}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{1n}, L.V{2n}}, L.F{L.V{0n}, L.V{1n}}, L.F{L.V{1n}, L.V{2n}}, L.F{L.P{L.V{2n}, L.P{L.V{2n}, L.C{8n}}}, L.V{3n}}], (et2, (Ad2.end.most(f2, ds, max, is0), (et2, (Ad2.end.most(f2, ds, max, is0), (steps, Unit{}))))), {==}) : Sp.Le(4n+Nat.add(e, e), q)}
      +hi = {(%yes : {Ar0.High.run(own9, q, Me0.Need(e), t, fs) == Nt.Res.ret{_, u} : Nt.Res}; er) : {Ar0.High.run(own9, q, Me0.Need(e), t, fs) == Nt.Res.ret{Nt.Wd.num{e}, u} : Nt.Res}}
      +su = {Ah.shift.trans(o, tp, s, t, u, sh, Ah.shift.of(o, tp, t, u, mv)) : Ah.Shift(o, tp, s, u)}
      sweep.marks(own9, y, z, q, o, tp, pages, max, d0, ds, vs, us, s, u, Sweep.run(own9, 1n+q, s, fs), fs, found, hm, is0, (room, (c2, hq)), tops, Me0.ready.moves(q, o, tp, pages, us, t, u, mv, ready), su, Me0.top.shift(o, s, u, tp, su, tt), fz, ot, ft,
        +v => +w2 => +r => cl => tv => sc => g => code.goes(own9, s, t, u, v, w2, y, z, q, tp, e, ws, pg, f, f2, r, fs, found, fz, hf, t8, tt, hl, {==}, K.le.trans(1n, e, A.Flat.end(f), K.le.trans(1n, 8n, e, {==}, Am.end.low(ds)), et), i1, Ft.below(e, A.Flat.end(f), c, et), Ft.below(Me0.Need(e), A.Flat.end(f), c, nt), hi, {==}, K.le.trans(8n, e, A.Flat.end(f2), Am.end.low(ds), et2), Ft.below(Nat.add(Me0.Need(e), e), A.Flat.end(f2), c2, room),
          cl, tv, (%eo : {Mk0.Scan.run(own9, q, _, tp, e, v, fs) == Nt.Res.ret{Nt.Wd.num{0n}, w2} : Nt.Res}; sc), g), low9, fr9)

def sweep.healed(+own9: Gv9.Low, +y: Rt.Layout, +z: Nat, +q: Nat, +o: Nat, +tp: Nat, +pages: Nat, +max: Nat, +ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>, +found: Me0.Sweep.found(y, z, fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +steps: Sp.Le(Ac.Steps(max), q), +hv: Sp.Le(1n+M.len(vs), q), +pp: Sp.Le(pages, U32.to_nat(Sp.Pages.most())), +hy: Sp.Le(tp, Nat.mul(pages, Nt.Page.words())),
  +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +ot: Sp.Le(Rt.Layout.old(y), tp), +ft: {Nt.Nat.fits(tp) == True{} : Bool}, +eo: {2n+o == Rt.Layout.old(y) : Nat}, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +i0: A.Is(ws, 0n, Nt.Wd.num{A.Dir.end(ds)}), +t8: Sp.Le(8n, Nat.mul(pg, Nt.Page.words())), +tt: Wa.Top.is(s, tp), +fh: Ar.High.found(fs), +ey: {Nat.add(M.len(vs), 2n+o) == tp : Nat}, +ep: {Ah.State.pages(Me0.First(s, ws, pg, z)) == pages : Nat}, +em: {Sp.State.max(Me0.First(s, ws, pg, z)) == max : Nat},
  h: He.Healed(ds, ds, vs, o, tp, max, Me0.First(s, ws, pg, z), He0.Heal.run(own9, q, 2n+o, tp, Me0.First(s, ws, pg, z), fs)), +low9: Sp.Le(Gv9.Lo(own9), 2n+o), +fr9: Gv9.Till(own9, 2n+o, tp)) -> Me0.Tidied(ds, vs, o, tp, max, s, Sweep.run(own9, 1n+q, s, fs)):
  match h:
    case Tuple{+t, Tuple{+es, Tuple{+us, Tuple{Tuple{+sh, Tuple{+is1, st}}, Tuple{+wd, Inr{Tuple{er, sames}}}}}}}:
      +s1 = Me0.First(s, ws, pg, z)
      +f1 = {Nt.Wd.flat{Nt.Flat.sets(ws, 4n, Nt.Wd.num{Ft.Words(z)}), pg} : Nt.Wd}
      (t, (es, (us, (code.full(own9, s, t, y, z, q, tp, ws, pg, fs, found, fz, hf, t8, tt, (%eo : {He0.Heal.run(own9, q, _, tp, s1, fs) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}; er)), (Ah.shift.trans(o, tp, s, s1, t, Ah.shift.of(o, tp, s, s1, As.moves.with(s, f1)), sh), (is1, (wd, sames)))))))
    case Tuple{+t, Tuple{+es, Tuple{+us, Tuple{Tuple{+sh, Tuple{+is1, st}}, Tuple{+wd, Inl{Tuple{er, Tuple{+tops, gr}}}}}}}}:
      +s1 = Me0.First(s, ws, pg, z)
      +f1 = {Nt.Wd.flat{Nt.Flat.sets(ws, 4n, Nt.Wd.num{Ft.Words(z)}), pg} : Nt.Wd}
      +f = Nt.State.flat(t)
      +e = A.Dir.end(es)
      +en = {Me0.tops.len(ds, es, vs, us, tops) : {M.len(vs) == M.len(us) : Nat}}
      +c = {As.flat.cap(f, es, max, hm, is1) : Ft.Cap(Sp.Pages.most(), A.Flat.end(f))}
      +et = {Ar.flat.end(f, es, max, is1) : Sp.Le(e, A.Flat.end(f))}
      +nt = {K.le.trans(Me0.Need(e), e, A.Flat.end(f), Me0.need.le(e, Am.end.low(es)), et) : Sp.Le(Me0.Need(e), A.Flat.end(f))}
      +i1 = {(%Equal.sym(Nt.Wd, Nt.State.flat(s1), f1, Ao.flat.with(s, f1)) : A.Is(Nt.Flat.ws(_), 0n, Nt.Wd.num{A.Dir.end(ds)}); Am.is.out([Am.Put{4n, Nt.Wd.num{Ft.Words(z)}}], ws, 0n, 1n, 0n, Nt.Wd.num{A.Dir.end(ds)}, {==}, {==}, (Inr{{==}}, Unit{}), i0)) : A.Is(Nt.Flat.ws(Nt.State.flat(s1)), 0n, Nt.Wd.num{A.Dir.end(ds)})}
      +xx = {K.le.trans(1n+max, 1n+Ad2.Most(max), q, Ac.max.most(max), L.lin([Ad2.Most(max), q], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.V{0n}, L.P{L.V{0n}, L.C{8n}}}, L.V{1n}}], (steps, Unit{}), {==})) : Sp.Le(1n+max, q)}
      sweep.high(own9, y, z, q, o, tp, pages, max, ds, es, vs, us, s, ws, pg, t, fs, found, hm, steps, fz, ot, ft, eo, hf, t8, tt, (%eo : {He0.Heal.run(own9, q, _, tp, s1, fs) == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}; er), Me0.ends.some(s1, t, ds, es, i1, gr, Me0.ends.of(es, f, max, is1)), tops,
        ((%en : {Hp.Mem.words(_, Sp.State.mem(t), 2n+o) == us : List<&2, Nt.Wd>}; wd), ((%en : {Nat.add(_, 2n+o) == tp : Nat}; ey), (Equal.trans(Nat, Ah.State.pages(t), Ah.State.pages(s1), pages, Ah.shift.pages(o, tp, s1, t, sh), ep), (Ft.cap.of(Sp.Pages.most(), pages, pp), (hy, (%en : Sp.Le(1n+_, q); hv)))))),
        Ah.shift.trans(o, tp, s, s1, t, Ah.shift.of(o, tp, s, s1, As.moves.with(s, f1)), sh), et, c, nt,
        Ar0.high.run(own9, q, Me0.Need(e), es, max, fs, fh, hm, Me0.need.ask(Me0.Need(e), A.Flat.end(f), c, nt), t, f, {==}, Equal.trans(Nat, Sp.State.max(t), Sp.State.max(s1), max, Ah.shift.max(o, tp, s1, t, sh), em), is1, K.le.trans(1n+max, q, Nat.add(q, Nt.Flat.pages(f)), xx, K.le.add(q, Nt.Flat.pages(f)))), low9, fr9)

def sweep.run(+own9: Gv9.Low, +y: Rt.Layout, +z: Nat, +q: Nat, +o: Nat, +tp: Nat, +pages: Nat, +max: Nat, +ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>, +found: Me0.Sweep.found(y, z, fs), sure: Me0.Sure(y, z, q, o, tp, pages, max, ds, vs, s, ws, pg), +low9: Sp.Le(Gv9.Lo(own9), 2n+o), +fr9: Gv9.Till(own9, 2n+o, tp)) -> Me0.Tidied(ds, vs, o, tp, max, s, Sweep.run(own9, 1n+q, s, fs)):
  ((+hf, (+i0, (+heaps, fines))), ((+hm, (+pp, (+hy, (+tt, eo0)))), (+fz, hq0))) = sure
  +hq = {hq0 : Sp.Le(Nat.add(M.len(vs), 1n+Ac.Steps(max)), q)}
  +eo = {eo0 : {2n+o == Rt.Layout.old(y) : Nat}}
  +n = M.len(vs)
  +hv = {L.lin([n, Ac.Steps(max), q], L.P{L.C{1n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}}], (hq, Unit{}), {==}) : Sp.Le(1n+n, q)}
  +j = Nat.sub(q, 1n+n)
  +ej = {Me0.fuel(n, q, hv) : {Nat.add(n, 1n+j) == q : Nat}}
  +cy = {Ft.cap.of(Sp.Pages.most(), pages, pp) : Ft.Cap(Sp.Pages.most(), Nat.mul(pages, Nt.Page.words()))}
  +h1 = {Me0.firsts.is(vs, o, tp, pages, max, ds, s, ws, pg, z, fz, hf, heaps) : He.Heaps(vs, o, tp, pages, max, ds, Me0.First(s, ws, pg, z))}
  sweep.healed(own9, y, z, q, o, tp, pages, max, ds, vs, s, ws, pg, fs, found, hm, L.lin([n, Ac.Steps(max), q], L.V{1n}, L.V{2n}, [L.F{L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}}], (hq, Unit{}), {==}), hv, pp, hy, fz, Me0.heaps.old(vs, o, tp, pages, max, ds, s, Rt.Layout.old(y), eo, heaps), Ft.below(tp, Nat.mul(pages, Nt.Page.words()), cy, hy), eo, hf, i0, (%hf : Sp.Le(8n, A.Flat.end(_)); Me0.heaps.top(vs, o, tp, pages, max, ds, s, heaps)), tt, Me0.found.high(y, z, fs, found), Me0.heaps.len(vs, o, tp, pages, max, ds, Me0.First(s, ws, pg, z), h1), Me0.heaps.pages(vs, o, tp, pages, max, ds, Me0.First(s, ws, pg, z), h1), Me0.heaps.max(vs, o, tp, pages, max, ds, Me0.First(s, ws, pg, z), h1),
    heal.at(own9, vs, ds, q, j, ej, o, tp, pages, max, Me0.First(s, ws, pg, z), fs, L.fst(He.Heal.found(fs), Sp.And(Ar.High.found(fs), Sp.And(Mk.Clear.found(fs), Sp.And(Mk.Scan.found(fs), Wa.Walk.found(y, z, fs)))), L.snd({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.sweep()}) == Some{Rt.Fun.tidy.sweep(y, z)} : Maybe<&2, Nt.Fun>}, Sp.And(He.Heal.found(fs), Sp.And(Ar.High.found(fs), Sp.And(Mk.Clear.found(fs), Sp.And(Mk.Scan.found(fs), Wa.Walk.found(y, z, fs))))), found)), hm, cy, hy,
      L.lin([n, Ac.Steps(max), q, j], L.V{1n}, L.V{3n}, [L.F{L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}}, L.F{L.V{2n}, L.P{L.V{0n}, L.P{L.C{1n}, L.V{3n}}}}], (hq, (L.eq.le(q, Nat.add(n, 1n+j), ej), Unit{})), {==}), fines, h1, low9, fr9), low9, fr9)
