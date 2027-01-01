# arr_heal.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/arr_heal.bend as Me0
import ./plain_gc_does.bend as D0
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ./plain_arr_heap.bend as Ah0
import ../../../../../Compiler/Runtime/proofs/arr_heap.bend as Ah
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../../Compiler/Runtime/proofs/arr_marks.bend as Mk
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/arr_get.bend as Ag
import ../../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../../Compiler/Runtime/proofs/gc_held.bend as Hd
import ./plain_arr_copy.bend as Ac0
import ../../../../../Compiler/Runtime/proofs/arr_dir.bend as Ad
import ../../../../../Compiler/Runtime/proofs/arr_state.bend as As
import ../../../../../Compiler/Runtime/proofs/arr_made.bend as Ad2
import ../../../../../Compiler/Runtime/proofs/arr_seal.bend as Ase
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/arr_copy.bend as Ac
import ../../../../../Compiler/Runtime/proofs/arr_cell.bend as Ace
import ../../../../../Compiler/Runtime/proofs/arr_els.bend as Ae
import ../../../../../Compiler/Runtime/proofs/arr_half.bend as Afh
import ../../../../../Compiler/Runtime/proofs/arr_set.bend as Ast
import ../../../../../Compiler/Runtime/proofs/arr_ver.bend as Av
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft

def Heal.run(+own9: Gv9.Low, +k: Nat, +x: Nat, +y: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.tidy.heal()}, [Nt.Wd.adr{x}, Nt.Wd.adr{y}], s, fs)

def heal.end(+own9: Gv9.Low, s: Nt.State, +j: Nat, +x: Nat, +y: Nat, +fs: List<&2, Nt.Fun>, found: Me0.Heal.found(fs), +eq: {x == y : Nat}) -> {Heal.run(own9, 1n+j, x, y, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      (code, _) = found
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      D0.fun.run(own9, Rt.Fun.tidy.heal(), j, [Nt.Wd.adr{x}, Nt.Wd.adr{y}], s0, fs, Nt.Res.ret{Nt.Wd.num{0n}, s0}, code, {==},
        Inl{(O.some(Bool, Nat.is_eq(x, y), True{}, (%eq : {Nat.is_eq(x, _) == True{} : Bool}; K.eq.refl(x))), (Nt.Wd.num{0n}, ({==}, {==})))}, {==})

def heal.skip(+own9: Gv9.Low, s: Nt.State, +j: Nat, +x: Nat, +y: Nat, +v: Nt.Wd, +o: Nt.Res, +fs: List<&2, Nt.Fun>, found: Me0.Heal.found(fs), +lt: Sp.Le(1n+x, y), +hy: Sp.Le(y, Nat.mul(Ah.State.pages(s), Nt.Page.words())), +fx: {Nt.Nat.fits(1n+x) == True{} : Bool}, +hv: {Nt.Mem.get(Sp.State.mem(s), x) == v : Nt.Wd},
  no: Mk.No.arr(v), h: {Heal.run(own9, j, 1n+x, y, s, fs) == o : Nt.Res}, +low9: Sp.Le(Gv9.Lo(own9), x), +fr9: Gv9.Till(own9, x, y)) -> {Heal.run(own9, 1n+j, x, y, s, fs) == o : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      (code, _) = found
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      D0.fun.run(own9, Rt.Fun.tidy.heal(), j, [Nt.Wd.adr{x}, Nt.Wd.adr{y}], s0, fs, o, code, {==},
        Inr{(O.some(Bool, Nat.is_eq(x, y), False{}, M.ne.lt(x, y, lt)), (v, (Ah0.load(own9, m, pages, x, v, K.le.trans(1n+x, y, Nat.mul(pages, Nt.Page.words()), lt, hy), hv, low9, Gv9.till.free(own9, x, y, 1n, lt, fr9)), Inr{(no, ([Nt.Wd.adr{1n+x}, Nt.Wd.adr{y}], (Me0.next.words(x, y, fx), h)))})))}, {==})

def heal.newest(+own9: Gv9.Low, s: Nt.State, +j: Nat, +x: Nat, +y: Nat, +a: Nat, +i: Nat, +k: Nat, +uv: Bool, +t: A.Sh, +b: Nat, +c: Nat, +f: Nt.Wd, +o: Nt.Res, +fs: List<&2, Nt.Fun>, found: Me0.Heal.found(fs), +lt: Sp.Le(1n+x, y), +hy: Sp.Le(y, Nat.mul(Ah.State.pages(s), Nt.Page.words())), +fx: {Nt.Nat.fits(1n+x) == True{} : Bool},
  +hv: {Nt.Mem.get(Sp.State.mem(s), x) == Nt.Wd.arr{a, i, k, uv} : Nt.Wd}, +hf: {Nt.State.flat(s) == f : Nt.Wd}, rd: Me0.Read(f, a, t, b, c), e: {Nat.is_eq(c, a) == True{} : Bool}, h: {Heal.run(own9, j, 1n+x, y, s, fs) == o : Nt.Res}, +low9: Sp.Le(Gv9.Lo(own9), x), +fr9: Gv9.Till(own9, x, y)) -> {Heal.run(own9, 1n+j, x, y, s, fs) == o : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      (code, _) = found
      ((ia, (na, fa0)), ((ib, (nb, fb)), fc)) = rd
      +fa = {fa0 : {Nt.Nat.fits(a) == True{} : Bool}}
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +v = {Nt.Wd.arr{a, i, k, uv} : Nt.Wd}
      +tw = A.Sh.wd(t, b)
      D0.fun.run(own9, Rt.Fun.tidy.heal(), j, [Nt.Wd.adr{x}, Nt.Wd.adr{y}], s0, fs, o, code, {==},
        Inr{(O.some(Bool, Nat.is_eq(x, y), False{}, M.ne.lt(x, y, lt)), (v, (Ah0.load(own9, m, pages, x, v, K.le.trans(1n+x, y, Nat.mul(pages, Nt.Page.words()), lt, hy), hv, low9, Gv9.till.free(own9, x, y, 1n, lt, fr9)), Inl{({==},
          (tw, (Ao.fetch(s0, f, Nt.Op.run(Nt.Op.adr{}, v, Hd.any()), a, tw, hf, Me0.adr.exp(a, i, k, uv, fa), na, ia),
            (Nt.Wd.num{c}, (Ao.fetch(s0, f, Nt.Op.run(Nt.Op.adr{}, tw, Hd.any()), b, Nt.Wd.num{c}, hf, Ag.sh.adr(t, b, fb), nb, ib),
              Inl{(Me0.newest.exp(a, i, k, uv, c, True{}, fa, fc, e), ([Nt.Wd.adr{1n+x}, Nt.Wd.adr{y}], (Me0.next.words(x, y, fx), h)))})))))})))}, {==})

def heal.full(+own9: Gv9.Low, s: Nt.State, u: Nt.State, +j: Nat, +x: Nat, +y: Nat, +a: Nat, +i: Nat, +k: Nat, +uv: Bool, +t: A.Sh, +b: Nat, +c: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, found: Me0.Heal.found(fs), +lt: Sp.Le(1n+x, y), +hy: Sp.Le(y, Nat.mul(Ah.State.pages(s), Nt.Page.words())),
  +hv: {Nt.Mem.get(Sp.State.mem(s), x) == Nt.Wd.arr{a, i, k, uv} : Nt.Wd}, +hf: {Nt.State.flat(s) == f : Nt.Wd}, rd: Me0.Read(f, a, t, b, c), e: {Nat.is_eq(c, a) == False{} : Bool}, run: {Ac0.Copy.run(own9, j, Nt.Wd.arr{a, i, k, uv}, 0n, Nt.Wd.none{}, A.Sh.wd(t, b), s, fs) == Nt.Res.ret{Nt.Wd.none{}, u} : Nt.Res}, +low9: Sp.Le(Gv9.Lo(own9), x), +fr9: Gv9.Till(own9, x, y)) ->
  {Heal.run(own9, 1n+j, x, y, s, fs) == Nt.Res.ret{Nt.Wd.none{}, u} : Nt.Res}:
  match s u:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nt.State{+m1, +gs1, +pages1, +max1, +oks1}:
      (code, _) = found
      ((ia, (na, fa0)), ((ib, (nb, fb)), fc)) = rd
      +fa = {fa0 : {Nt.Nat.fits(a) == True{} : Bool}}
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +u0 = {Nt.State{m1, gs1, pages1, max1, oks1} : Nt.State}
      +v = {Nt.Wd.arr{a, i, k, uv} : Nt.Wd}
      +tw = A.Sh.wd(t, b)
      D0.fun.run(own9, Rt.Fun.tidy.heal(), j, [Nt.Wd.adr{x}, Nt.Wd.adr{y}], s0, fs, Nt.Res.ret{Nt.Wd.none{}, u0}, code, {==},
        Inr{(O.some(Bool, Nat.is_eq(x, y), False{}, M.ne.lt(x, y, lt)), (v, (Ah0.load(own9, m, pages, x, v, K.le.trans(1n+x, y, Nat.mul(pages, Nt.Page.words()), lt, hy), hv, low9, Gv9.till.free(own9, x, y, 1n, lt, fr9)), Inl{({==},
          (tw, (Ao.fetch(s0, f, Nt.Op.run(Nt.Op.adr{}, v, Hd.any()), a, tw, hf, Me0.adr.exp(a, i, k, uv, fa), na, ia),
            (Nt.Wd.num{c}, (Ao.fetch(s0, f, Nt.Op.run(Nt.Op.adr{}, tw, Hd.any()), b, Nt.Wd.num{c}, hf, Ag.sh.adr(t, b, fb), nb, ib),
              Inr{(Me0.newest.exp(a, i, k, uv, c, False{}, fa, fc, e), ([v, Nt.Wd.num{0n}, Nt.Wd.none{}, tw], (Nt.Wd.none{}, (u0, ({==}, (run, Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))}))))))})))))})))}, {==})

def heal.copied(+own9: Gv9.Low, s: Nt.State, u: Nt.State, +j: Nat, +x: Nat, +y: Nat, +a: Nat, +i: Nat, +k: Nat, +uv: Bool, +d: Nat, +t: A.Sh, +b: Nat, +c: Nat, +f: Nt.Wd, +o: Nt.Res, +fs: List<&2, Nt.Fun>, found: Me0.Heal.found(fs), +lt: Sp.Le(1n+x, y), +hy: Sp.Le(y, Nat.mul(Ah.State.pages(s), Nt.Page.words())), +hu: Sp.Le(y, Nat.mul(Ah.State.pages(u), Nt.Page.words())), +two: Sp.Le(Gv9.Lo(own9), x), +fx: {Nt.Nat.fits(1n+x) == True{} : Bool},
  +hv: {Nt.Mem.get(Sp.State.mem(s), x) == Nt.Wd.arr{a, i, k, uv} : Nt.Wd}, +hf: {Nt.State.flat(s) == f : Nt.Wd}, rd: Me0.Read(f, a, t, b, c), e: {Nat.is_eq(c, a) == False{} : Bool}, run: {Ac0.Copy.run(own9, j, Nt.Wd.arr{a, i, k, uv}, 0n, Nt.Wd.none{}, A.Sh.wd(t, b), s, fs) == Nt.Res.ret{Nt.Wd.arr{d, 0n, k, True{}}, u} : Nt.Res},
  h: {Heal.run(own9, j, 1n+x, y, Ah.Write(u, x, Nt.Wd.arr{d, 0n, k, True{}}), fs) == o : Nt.Res}, +fr9: Gv9.Till(own9, x, y)) -> {Heal.run(own9, 1n+j, x, y, s, fs) == o : Nt.Res}:
  match s u:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nt.State{+m1, +gs1, +pages1, +max1, +oks1}:
      (code, _) = found
      ((ia, (na, fa0)), ((ib, (nb, fb)), fc)) = rd
      +fa = {fa0 : {Nt.Nat.fits(a) == True{} : Bool}}
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +u0 = {Nt.State{m1, gs1, pages1, max1, oks1} : Nt.State}
      +v = {Nt.Wd.arr{a, i, k, uv} : Nt.Wd}
      +w = {Nt.Wd.arr{d, 0n, k, True{}} : Nt.Wd}
      +tw = A.Sh.wd(t, b)
      D0.fun.run(own9, Rt.Fun.tidy.heal(), j, [Nt.Wd.adr{x}, Nt.Wd.adr{y}], s0, fs, o, code, {==},
        Inr{(O.some(Bool, Nat.is_eq(x, y), False{}, M.ne.lt(x, y, lt)), (v, (Ah0.load(own9, m, pages, x, v, K.le.trans(1n+x, y, Nat.mul(pages, Nt.Page.words()), lt, hy), hv, two, Gv9.till.free(own9, x, y, 1n, lt, fr9)), Inl{({==},
          (tw, (Ao.fetch(s0, f, Nt.Op.run(Nt.Op.adr{}, v, Hd.any()), a, tw, hf, Me0.adr.exp(a, i, k, uv, fa), na, ia),
            (Nt.Wd.num{c}, (Ao.fetch(s0, f, Nt.Op.run(Nt.Op.adr{}, tw, Hd.any()), b, Nt.Wd.num{c}, hf, Ag.sh.adr(t, b, fb), nb, ib),
              Inr{(Me0.newest.exp(a, i, k, uv, c, False{}, fa, fc, e), ([v, Nt.Wd.num{0n}, Nt.Wd.none{}, tw], (w, (u0, ({==}, (run, Inr{({==},
                (x, (w, (Ah.Write(u0, x, w), ({==}, ({==}, (Ah0.store(own9, u0, x, w, K.le.trans(1n+x, y, Nat.mul(pages1, Nt.Page.words()), lt, hu), two, Gv9.till.free(own9, x, y, 1n, lt, fr9)),
                  ([Nt.Wd.adr{1n+x}, Nt.Wd.adr{y}], (Me0.next.words(x, y, fx), h)))))))))}))))))})))))})))}, {==})

def Heal.less(+own9: Gv9.Low, +d0: List<&2, A.Blk>, +rest: List<&2, Nt.Wd>, +p: Nat, +q: Nat, +y: Nat, +pages: Nat, +max: Nat, +fs: List<&2, Nt.Fun>) -> Type:
  @+s: Nt.State -> @+ds: List<&2, A.Blk> -> A.Dir.after(d0, ds) -> Me0.Heaps(rest, 1n+q, y, pages, max, ds, s) -> Me0.Healed(d0, ds, rest, 1n+q, y, max, s, Heal.run(own9, p, 3n+q, y, s, fs))

def step.keep(+own9: Gv9.Low, +d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +v: Nt.Wd, +rest: List<&2, Nt.Wd>, +p: Nat, +q: Nat, +y: Nat, +pages: Nat, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, ih: Heal.less(own9, d0, rest, p, q, y, pages, max, fs), +af: A.Dir.after(d0, ds), +h: Me0.Heaps(Con{v, rest}, q, y, pages, max, ds, s), +top: Me0.Top(d0, ds, v, v),
  up: @+x: Nt.Res -> {Heal.run(own9, p, 3n+q, y, s, fs) == x : Nt.Res} -> {Heal.run(own9, 1n+p, 2n+q, y, s, fs) == x : Nt.Res}) -> Me0.Healed(d0, ds, Con{v, rest}, q, y, max, s, Heal.run(own9, 1n+p, 2n+q, y, s, fs)):
  Me0.healed.con(d0, ds, ds, v, v, rest, q, y, max, s, s, Heal.run(own9, p, 3n+q, y, s, fs), Heal.run(own9, 1n+p, 2n+q, y, s, fs), Ah.shift.of(q, y, s, s, As.moves.refl(s)), Ad.stay.refl(ds), Inl{{==}}, top, Me0.heaps.word(v, rest, q, y, pages, max, ds, s, h), up, ih(s, ds, af, Me0.heaps.next(v, rest, q, y, pages, max, ds, s, h)))

def step.old(+own9: Gv9.Low, +d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +a: Nat, +i: Nat, +k: Nat, +uv: Bool, +z: Sp.Tree, +t: A.Sh, +b: Nat, +c: Nat, +rest: List<&2, Nt.Wd>, +p: Nat, +q: Nat, +y: Nat, +pages: Nat, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Me0.Heal.found(fs), ih: Heal.less(own9, d0, rest, p, q, y, pages, max, fs), +af: A.Dir.after(d0, ds), +arr: A.Arr(d0, a, i, k, z), +fines: Me0.Fines(d0, rest),
  +h: Me0.Heaps(Con{Nt.Wd.arr{a, i, k, uv}, rest}, q, y, pages, max, ds, s), +room: Me0.Room(q, y, pages, s), +rd: Me0.Read(Nt.State.flat(s), a, t, b, c), +ne: {Nat.is_eq(c, a) == False{} : Bool}, g: Ad2.Bears(ds, max, s, Ac0.Copy.run(own9, p, Nt.Wd.arr{a, i, k, uv}, 0n, Nt.Wd.none{}, A.Sh.wd(t, b), s, fs), k, z), +low9: Sp.Le(Gv9.Lo(own9), 2n+q), +fr9: Gv9.Till(own9, 2n+q, y)) -> Me0.Healed(d0, ds, Con{Nt.Wd.arr{a, i, k, uv}, rest}, q, y, max, s, Heal.run(own9, 1n+p, 2n+q, y, s, fs)):
  match room g:
    case Tuple{+lt, Tuple{+hy, Tuple{+hy2, +fx}}} Inl{Tuple{+u, Tuple{e, Tuple{+mv, is0}}}}:
      +v = {Nt.Wd.arr{a, i, k, uv} : Nt.Wd}
      +vs = {Con{v, rest} : List<&2, Nt.Wd>}
      (u, (ds, (vs, ((Ah.shift.of(q, y, s, u, mv), (is0, Ad.stay.refl(ds))), (Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(M.len(vs), Sp.State.mem(u), 2n+q), Hp.Mem.words(M.len(vs), Sp.State.mem(s), 2n+q), vs, Ah.moves.words(M.len(vs), s, u, q, mv), L.fst({Hp.Mem.words(M.len(vs), Sp.State.mem(s), 2n+q) == vs : List<&2, Nt.Wd>}, Sp.And({Nat.add(M.len(vs), 2n+q) == y : Nat}, Sp.And({Ah.State.pages(s) == pages : Nat}, Sp.And({Sp.State.max(s) == max : Nat}, A.Flat.is(Nt.State.flat(s), ds, max)))), h)),
        Inr{(heal.full(own9, s, u, p, 2n+q, y, a, i, k, uv, t, b, c, Nt.State.flat(s), fs, found, lt, hy, Me0.heaps.word(v, rest, q, y, pages, max, ds, s, h), {==}, rd, ne, e, low9, fr9), Me0.fines.same(d0, ds, vs, af, (Inr{(a, (i, (k, (uv, (z, ({==}, arr))))))}, fines)))})))))
    case Tuple{+lt, Tuple{+hy, Tuple{+hy2, +fx}}} Inr{Tuple{+d, Tuple{+u, Tuple{+xs, Tuple{e, Tuple{+mv, Tuple{+is0, Tuple{+st, Tuple{+b2, Tuple{+t2, Tuple{+e2, Tuple{+ed, Tuple{+has, Tuple{fresh, ez}}}}}}}}}}}}}}:
      +v = {Nt.Wd.arr{a, i, k, uv} : Nt.Wd}
      +w = {Nt.Wd.arr{d, 0n, k, True{}} : Nt.Wd}
      +s2 = Ah.Write(u, 2n+q, w)
      +sh = {Ah.shift.trans(q, y, s, u, s2, Ah.shift.of(q, y, s, u, mv), Ah.shift.write(q, y, u, w, lt)) : Ah.Shift(q, y, s, s2)}
      Me0.healed.con(d0, ds, xs, v, w, rest, q, y, max, s, s2, Heal.run(own9, p, 3n+q, y, s2, fs), Heal.run(own9, 1n+p, 2n+q, y, s, fs), sh, st, Inr{(b2, (Ase.New(t2, k, e2), ({==}, has)))}, Inr{(a, (i, (k, (d, (0n, (uv, (True{}, (z, ({==}, ({==}, (arr, (b2, (t2, (k, (e2, (Nil{}, (ed, (has, Me0.fresh.part(t2, k, e2, z, fresh, ez)))))))))))))))))))}, Ah.write.word(u, 2n+q, w),
        +x => r => heal.copied(own9, s, u, p, 2n+q, y, a, i, k, uv, d, t, b, c, Nt.State.flat(s), x, fs, found, lt, hy, (%Equal.sym(Nat, Ah.State.pages(u), Ah.State.pages(s), Ah.shift.pages(q, y, s, u, Ah.shift.of(q, y, s, u, mv))) : Sp.Le(y, Nat.mul(_, Nt.Page.words())); hy), low9, fx, Me0.heaps.word(v, rest, q, y, pages, max, ds, s, h), {==}, rd, ne, e, r, fr9),
        ih(s2, xs, Ad.after.trans(d0, ds, xs, af, Ad.stay.after(ds, xs, st)), Me0.heaps.write(rest, q, y, pages, max, ds, xs, s, u, w, mv, is0, Me0.heaps.next(v, rest, q, y, pages, max, ds, s, h))))

def step.new(+own9: Gv9.Low, +d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +a: Nat, +i: Nat, +k: Nat, +uv: Bool, +z: Sp.Tree, +t: A.Sh, +ea: List<&2, A.Row()>, +b: Nat, +m: Nat, +eb: List<&2, A.Row()>, +us: List<&2, A.Old>, +rest: List<&2, Nt.Wd>, +p: Nat, +q: Nat, +y: Nat, +pages: Nat, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Me0.Heal.found(fs), ih: Heal.less(own9, d0, rest, p, q, y, pages, max, fs), +af: A.Dir.after(d0, ds), +arr: A.Arr(d0, a, i, k, z), +fines: Me0.Fines(d0, rest),
  +h: Me0.Heaps(Con{Nt.Wd.arr{a, i, k, uv}, rest}, q, y, pages, max, ds, s), +room: Me0.Room(q, y, pages, s), +rd: Me0.Read(Nt.State.flat(s), a, t, b, A.Olds.top(us, 2n+b)), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +has: A.Dir.has(ds, b, A.Blk{t, m, eb, us}), +at: {A.Vers.at(us, eb, 2n+b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>},
  +le: Sp.Le(Nat.add(Nt.Flat.size(k), i), A.Els.len(ea)), +is_at: {Nt.Flat.is_at(k, i) == True{} : Bool}, +ez: {z == A.Els.tree(t, k, i, ea) : Sp.Tree}, +steps: Sp.Le(Ac.Steps(max), p), eq: Ae.Known(Nat.is_eq(A.Olds.top(us, 2n+b), a)), +low9: Sp.Le(Gv9.Lo(own9), 2n+q), +fr9: Gv9.Till(own9, 2n+q, y)) -> Me0.Healed(d0, ds, Con{Nt.Wd.arr{a, i, k, uv}, rest}, q, y, max, s, Heal.run(own9, 1n+p, 2n+q, y, s, fs)):
  match room eq:
    case Tuple{+lt, Tuple{+hy, Tuple{+hy2, +fx}}} Inl{+yes}:
      +c = A.Olds.top(us, 2n+b)
      +v = {Nt.Wd.arr{a, i, k, uv} : Nt.Wd}
      +ce = {K.eq.nat(c, a, yes) : {c == a : Nat}}
      +ee = {Ast.vers.top(us, eb, 2n+b, a, ea, ce, at) : {eb == ea : List<&2, A.Row()>}}
      step.keep(own9, d0, ds, v, rest, p, q, y, pages, max, s, fs, ih, af, h, Inr{(a, (i, (k, (a, (i, (uv, (uv, (z, ({==}, ({==}, (arr, (b, (t, (m, (eb, (us, (Equal.sym(Nat, c, a, ce), (has, (%Equal.sym(List<&2, A.Row()>, eb, ea, ee) : Sp.And(Sp.Le(Nat.add(Nt.Flat.size(k), i), A.Els.len(_)), Sp.And({Nt.Flat.is_at(k, i) == True{} : Bool}, {z == A.Els.tree(t, k, i, _) : Sp.Tree})); (le, (is_at, ez)))))))))))))))))))))},
        +x => r => heal.newest(own9, s, p, 2n+q, y, a, i, k, uv, t, b, c, Nt.State.flat(s), x, fs, found, lt, hy, fx, Me0.heaps.word(v, rest, q, y, pages, max, ds, s, h), {==}, rd, yes, r, low9, fr9))
    case _ Inr{+no}:
      +f = Nt.State.flat(s)
      +mf = {Me0.heaps.flat(Con{Nt.Wd.arr{a, i, k, uv}, rest}, q, y, pages, max, ds, s, h) : Sp.And({Sp.State.max(s) == max : Nat}, A.Flat.is(f, ds, max))}
      +flat = {L.snd({Sp.State.max(s) == max : Nat}, A.Flat.is(f, ds, max), mf) : A.Flat.is(f, ds, max)}
      +sees = {(b, (A.Blk{t, m, eb, us}, (has, ({==}, at)))) : A.Dir.sees(ds, a, t, ea)}
      +fi = {Ace.dir.fine(ds, Nt.Flat.ws(f), a, t, ea, Av.flat.dir(f, ds, max, flat), sees) : Sp.And(A.Sh.fine(t), A.Els.fine(A.Sh.r(t), ea))}
      step.old(own9, d0, ds, a, i, k, uv, z, t, b, A.Olds.top(us, 2n+b), rest, p, q, y, pages, max, s, fs, found, ih, af, arr, fines, h, room, rd, no,
        (%Equal.sym(Sp.Tree, z, A.Els.tree(t, k, i, ea), ez) : Ad2.Bears(ds, max, s, Ac0.Copy.run(own9, p, Nt.Wd.arr{a, i, k, uv}, 0n, Nt.Wd.none{}, A.Sh.wd(t, b), s, fs), k, _);
         Ac0.copy.born(own9, p, a, i, k, uv, 0n, Nt.Wd.none{}, None{}, t, b, A.Blk{t, m, eb, us}, ds, ea, max, s, f, fs, L.snd({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.heal()}) == Some{Rt.Fun.tidy.heal()} : Maybe<&2, Nt.Fun>}, Ac.Copy.found(fs), found), hm, {==}, L.fst({Sp.State.max(s) == max : Nat}, A.Flat.is(f, ds, max), mf), flat,
           (Me0.deep.of(k, i, Afh.fits.of(f, ds, max, a, t, ea, i, k, flat, sees, le, is_at)), (Unit{}, (le, fi))), (has, ({==}, at)), steps, {==})), low9, fr9)

def step.arr(+own9: Gv9.Low, +d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +a: Nat, +i: Nat, +k: Nat, +uv: Bool, +z: Sp.Tree, +rest: List<&2, Nt.Wd>, +p: Nat, +q: Nat, +y: Nat, +pages: Nat, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Me0.Heal.found(fs), ih: Heal.less(own9, d0, rest, p, q, y, pages, max, fs), +af: A.Dir.after(d0, ds), +arr: A.Arr(d0, a, i, k, z), +fines: Me0.Fines(d0, rest),
  +h: Me0.Heaps(Con{Nt.Wd.arr{a, i, k, uv}, rest}, q, y, pages, max, ds, s), +room: Me0.Room(q, y, pages, s), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +steps: Sp.Le(Ac.Steps(max), p), g: A.Arr(ds, a, i, k, z), +low9: Sp.Le(Gv9.Lo(own9), 2n+q), +fr9: Gv9.Till(own9, 2n+q, y)) -> Me0.Healed(d0, ds, Con{Nt.Wd.arr{a, i, k, uv}, rest}, q, y, max, s, Heal.run(own9, 1n+p, 2n+q, y, s, fs)):
  match g:
    case Tuple{+t, Tuple{+ea, Tuple{Tuple{+b, Tuple{A.Blk{+u, +m, +eb, +us}, Tuple{+has, Tuple{+sh, at0}}}}, Tuple{+le, Tuple{+is_at, ez0}}}}}:
      +ez = {ez0 : {z == A.Els.tree(t, k, i, ea) : Sp.Tree}}
      +at = {at0 : {A.Vers.at(us, eb, 2n+b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}}
      +has2 = {(%sh : A.Dir.has(ds, b, A.Blk{_, m, eb, us}); has) : A.Dir.has(ds, b, A.Blk{t, m, eb, us})}
      +flat = {L.snd({Sp.State.max(s) == max : Nat}, A.Flat.is(Nt.State.flat(s), ds, max), Me0.heaps.flat(Con{Nt.Wd.arr{a, i, k, uv}, rest}, q, y, pages, max, ds, s, h)) : A.Flat.is(Nt.State.flat(s), ds, max)}
      step.new(own9, d0, ds, a, i, k, uv, z, t, ea, b, m, eb, us, rest, p, q, y, pages, max, s, fs, found, ih, af, arr, fines, h, room, Me0.read.of(ds, max, Nt.State.flat(s), a, t, ea, b, m, eb, us, hm, flat, has2, at), hm, has2, at, le, is_at, ez, steps, Ae.known(Nat.is_eq(A.Olds.top(us, 2n+b), a)), low9, fr9)
    case Tuple{+t, Tuple{+ea, Tuple{Tuple{+b, Tuple{A.Gap{+n}, Tuple{_, Tuple{_, at}}}}, _}}}:
      K.none.some(List<&2, A.Row()>, Me0.Healed(d0, ds, Con{Nt.Wd.arr{a, i, k, uv}, rest}, q, y, max, s, Heal.run(own9, 1n+p, 2n+q, y, s, fs)), ea, at)
    case Tuple{+t, Tuple{+ea, Tuple{Tuple{+b, Tuple{A.Log{+n, +es}, Tuple{_, Tuple{_, at}}}}, _}}}:
      K.none.some(List<&2, A.Row()>, Me0.Healed(d0, ds, Con{Nt.Wd.arr{a, i, k, uv}, rest}, q, y, max, s, Heal.run(own9, 1n+p, 2n+q, y, s, fs)), ea, at)

def step.word(+own9: Gv9.Low, +d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +v: Nt.Wd, +rest: List<&2, Nt.Wd>, +p: Nat, +q: Nat, +y: Nat, +pages: Nat, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Me0.Heal.found(fs), ih: Heal.less(own9, d0, rest, p, q, y, pages, max, fs), +af: A.Dir.after(d0, ds), +fines: Me0.Fines(d0, rest),
  +h: Me0.Heaps(Con{v, rest}, q, y, pages, max, ds, s), +room: Me0.Room(q, y, pages, s), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +steps: Sp.Le(Ac.Steps(max), p), g: Me0.Fine(d0, v), +low9: Sp.Le(Gv9.Lo(own9), 2n+q), +fr9: Gv9.Till(own9, 2n+q, y)) -> Me0.Healed(d0, ds, Con{v, rest}, q, y, max, s, Heal.run(own9, 1n+p, 2n+q, y, s, fs)):
  match room g:
    case Tuple{+lt, Tuple{+hy, Tuple{+hy2, +fx}}} Inl{+no}:
      step.keep(own9, d0, ds, v, rest, p, q, y, pages, max, s, fs, ih, af, h, Inl{(no, {==})}, +x => r => heal.skip(own9, s, p, 2n+q, y, v, x, fs, found, lt, hy, fx, Me0.heaps.word(v, rest, q, y, pages, max, ds, s, h), no, r, low9, fr9))
    case _ Inr{Tuple{+a, Tuple{+i, Tuple{+k, Tuple{+uv, Tuple{+z, Tuple{+ev, +arr}}}}}}}:
      +w = {Nt.Wd.arr{a, i, k, uv} : Nt.Wd}
      +e = Equal.sym(Nt.Wd, v, w, ev)
      %e : Me0.Healed(d0, ds, Con{_, rest}, q, y, max, s, Heal.run(own9, 1n+p, 2n+q, y, s, fs))
      step.arr(own9, d0, ds, a, i, k, uv, z, rest, p, q, y, pages, max, s, fs, found, ih, af, arr, fines, (%ev : Me0.Heaps(Con{_, rest}, q, y, pages, max, ds, s); h), room, hm, steps, Me0.arr.after(d0, ds, a, i, k, z, af, arr), low9, fr9)

def heal.run(+own9: Gv9.Low, vs: List<&2, Nt.Wd>, +d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +j: Nat, +q: Nat, +y: Nat, +pages: Nat, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Me0.Heal.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +cy: Ft.Cap(Sp.Pages.most(), Nat.mul(pages, Nt.Page.words())), +hy: Sp.Le(y, Nat.mul(pages, Nt.Page.words())), +steps: Sp.Le(Ac.Steps(max), j),
  +af: A.Dir.after(d0, ds), +fines: Me0.Fines(d0, vs), +h: Me0.Heaps(vs, q, y, pages, max, ds, s), +low9: Sp.Le(Gv9.Lo(own9), 2n+q), +fr9: Gv9.Till(own9, 2n+q, y)) -> Me0.Healed(d0, ds, vs, q, y, max, s, Heal.run(own9, Nat.add(M.len(vs), 1n+j), 2n+q, y, s, fs)):
  match vs fines h:
    case Nil{} _ Tuple{_, Tuple{ey, Tuple{_, Tuple{_, is0}}}}:
      (s, (ds, (Nil{}, ((Ah.shift.of(q, y, s, s, As.moves.refl(s)), (is0, Ad.stay.refl(ds))), ({==}, Inl{(heal.end(own9, s, j, 2n+q, y, fs, found, ey), (Unit{}, Inl{{==}}))})))))
    case Con{+v, +rest} Tuple{+fv, +more} +h0:
      +p = Nat.add(M.len(rest), 1n+j)
      step.word(own9, d0, ds, v, rest, p, q, y, pages, max, s, fs, found, +s1 => +d1 => +a1 => +h1 => heal.run(own9, rest, d0, d1, j, 1n+q, y, pages, max, s1, fs, found, hm, cy, hy, steps, a1, more, h1, K.le.succ(Gv9.Lo(own9), 2n+q, low9), Gv9.till.up(own9, 2n+q, y, 1n, fr9)), af, more, h0, Me0.room.of(v, rest, q, y, pages, max, ds, s, cy, hy, h0), hm,
        L.lin([Ac.Steps(max), j, M.len(rest)], L.V{0n}, L.P{L.V{2n}, L.P{L.C{1n}, L.V{1n}}}, [L.F{L.V{0n}, L.V{1n}}], (steps, Unit{}), {==}), fv, low9, fr9)
