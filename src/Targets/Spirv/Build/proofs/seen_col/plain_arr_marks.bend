# arr_marks.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/arr_marks.bend as Me0
import ./plain_gc_does.bend as D0
import ../../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/arr_mem.bend as Am
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/arr_state.bend as As
import ./plain_arr_heap.bend as Ah0
import ../../../../../Compiler/Runtime/proofs/arr_heap.bend as Ah
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/arr_take.bend as Ak
import ../../../../../Compiler/Runtime/proofs/gc_held.bend as Hd

def Clear.run(+own9: Gv9.Low, +k: Nat, +x: Nat, +e: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.tidy.clear()}, [Nt.Wd.adr{x}, Nt.Wd.adr{e}], s, fs)

def clear.step(+own9: Gv9.Low, s: Nt.State, +q: Nat, +x: Nat, +e: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +o: Nt.Res, +fs: List<&2, Nt.Fun>, +found: Me0.Clear.found(fs), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +lt: Sp.Le(1n+x, e), +hi: Sp.Le(e, Nat.mul(pg, Nt.Page.words())),
  h: {Clear.run(own9, q, 1n+x, e, Me0.At(s, ws, pg, x, Nt.Wd.num{0n}), fs) == o : Nt.Res}) -> {Clear.run(own9, 1n+q, x, e, s, fs) == o : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +f = {Nt.Wd.flat{ws, pg} : Nt.Wd}
      +end = Nat.mul(pg, Nt.Page.words())
      +in = {K.le.trans(1n+x, e, end, lt, hi) : Sp.Le(1n+x, end)}
      D0.fun.run(own9, Rt.Fun.tidy.clear(), q, [Nt.Wd.adr{x}, Nt.Wd.adr{e}], s0, fs, o, found, {==},
        Inr{(O.some(Bool, Nat.is_eq(x, e), False{}, M.ne.lt(x, e, lt)), (Nt.Wd.num{0n}, (Me0.At(s0, ws, pg, x, Nt.Wd.num{0n}), ({==}, (Ao.store(s0, f, Some{Nt.Wd.adr{x}}, x, Nt.Wd.num{0n}, hf, {==}, in),
          ([Nt.Wd.adr{1n+x}, Nt.Wd.adr{e}], (Ao.cons(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{x}, Nt.Wd.num{1n}), Nt.Wd.adr{1n+x}, Some{[Nt.Wd.adr{e}]}, [Nt.Wd.adr{e}], Ao.plus(x, 1n, 1n+x, {==}, Ft.below(1n+x, end, c, in)), {==}), h)))))))}, {==})

def clear.end(+own9: Gv9.Low, s: Nt.State, +q: Nat, +x: Nat, +e: Nat, +fs: List<&2, Nt.Fun>, +found: Me0.Clear.found(fs), +eq: {x == e : Nat}) -> {Clear.run(own9, 1n+q, x, e, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      D0.fun.run(own9, Rt.Fun.tidy.clear(), q, [Nt.Wd.adr{x}, Nt.Wd.adr{e}], s0, fs, Nt.Res.ret{Nt.Wd.num{0n}, s0}, found, {==},
        Inl{(O.some(Bool, Nat.is_eq(x, e), True{}, (%eq : {Nat.is_eq(x, _) == True{} : Bool}; K.eq.refl(x))), (Nt.Wd.num{0n}, ({==}, {==})))}, {==})

def clear.up(+own9: Gv9.Low, +p: Nat, +k: Nat, +x: Nat, +e: Nat, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>, +found: Me0.Clear.found(fs), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +ee: {1n+Nat.add(p, x) == e : Nat}, +hi: Sp.Le(e, Nat.mul(pg, Nt.Page.words())),
  h: Me0.Cleared(p, 1n+x, Nt.Flat.sets(ws, x, Nt.Wd.num{0n}), pg, Me0.At(s, ws, pg, x, Nt.Wd.num{0n}), Clear.run(own9, k, 1n+x, e, Me0.At(s, ws, pg, x, Nt.Wd.num{0n}), fs))) -> Me0.Cleared(1n+p, x, ws, pg, s, Clear.run(own9, 1n+k, x, e, s, fs)):
  (+ps, (+t, ((+er, more), (+out, bits)))) = h
  +w = {Nt.Wd.num{0n} : Nt.Wd}
  +s1 = Me0.At(s, ws, pg, x, w)
  +ws1 = Nt.Flat.sets(ws, x, w)
  +r = {Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}
  (Con{Am.Put{x, w}, ps}, (t, (Me0.ran.put(s, ws, pg, x, w, Clear.run(own9, k, 1n+x, e, s1, fs), Clear.run(own9, 1n+k, x, e, s, fs), t, ps,
      clear.step(own9, s, k, x, e, ws, pg, r, fs, found, hf, c, L.le.skip(1n, p, x, e, L.le.eq(1n+Nat.add(p, x), e, ee)), hi, er), (er, more)),
    ((Inr{K.le.refl(x)}, Am.out.less(ps, 0n, 1n+x, 0n, x, {==}, L.le.up(1n, x), out)), (Inl{Am.is.out(ps, ws1, 0n, 1n+x, x, w, K.le.of_zero(x), K.le.refl(1n+x), out, Am.sets.same(ws, x, w))}, bits)))))

def clear.run(+own9: Gv9.Low, n: Nat, +j: Nat, +x: Nat, +e: Nat, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>, +found: Me0.Clear.found(fs), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +ee: {Nat.add(n, x) == e : Nat}, +hi: Sp.Le(e, Nat.mul(pg, Nt.Page.words()))) ->
  Me0.Cleared(n, x, ws, pg, s, Clear.run(own9, Nat.add(n, 1n+j), x, e, s, fs)):
  match n:
    case 0n:
      (Nil{}, (s, ((clear.end(own9, s, j, x, e, fs, found, ee), (As.moves.refl(s), hf)), (Unit{}, Unit{}))))
    case 1n+(+p):
      +w = {Nt.Wd.num{0n} : Nt.Wd}
      +ws1 = Nt.Flat.sets(ws, x, w)
      clear.up(own9, p, Nat.add(p, 1n+j), x, e, s, ws, pg, fs, found, hf, c, ee, hi,
        clear.run(own9, p, j, 1n+x, e, Me0.At(s, ws, pg, x, w), ws1, pg, fs, found, Ao.flat.with(s, Nt.Wd.flat{ws1, pg}), c, Equal.trans(Nat, Nat.add(p, 1n+x), 1n+Nat.add(p, x), e, L.ring([p, x], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, {==}, {==}), ee), hi))

def Scan.run(+own9: Gv9.Low, +k: Nat, +x: Nat, +y: Nat, +e: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.tidy.scan()}, [Nt.Wd.adr{x}, Nt.Wd.adr{y}, Nt.Wd.adr{e}], s, fs)

def scan.end(+own9: Gv9.Low, s: Nt.State, +j: Nat, +x: Nat, +y: Nat, +e: Nat, +fs: List<&2, Nt.Fun>, +found: Me0.Scan.found(fs), +eq: {x == y : Nat}) -> {Scan.run(own9, 1n+j, x, y, e, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      D0.fun.run(own9, Rt.Fun.tidy.scan(), j, [Nt.Wd.adr{x}, Nt.Wd.adr{y}, Nt.Wd.adr{e}], s0, fs, Nt.Res.ret{Nt.Wd.num{0n}, s0}, found, {==},
        Inl{(O.some(Bool, Nat.is_eq(x, y), True{}, (%eq : {Nat.is_eq(x, _) == True{} : Bool}; K.eq.refl(x))), (Nt.Wd.num{0n}, ({==}, {==})))}, {==})

def scan.skip(+own9: Gv9.Low, s: Nt.State, +j: Nat, +x: Nat, +y: Nat, +e: Nat, +v: Nt.Wd, +o: Nt.Res, +fs: List<&2, Nt.Fun>, +found: Me0.Scan.found(fs), +lt: Sp.Le(1n+x, y), +hy: Sp.Le(y, Nat.mul(Ah.State.pages(s), Nt.Page.words())), +fx: {Nt.Nat.fits(1n+x) == True{} : Bool}, +hv: {Nt.Mem.get(Sp.State.mem(s), x) == v : Nt.Wd},
  no: Me0.No.arr(v), h: {Scan.run(own9, j, 1n+x, y, e, s, fs) == o : Nt.Res}, +low9: Sp.Le(Gv9.Lo(own9), x), +fr9: Gv9.Till(own9, x, y)) -> {Scan.run(own9, 1n+j, x, y, e, s, fs) == o : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      D0.fun.run(own9, Rt.Fun.tidy.scan(), j, [Nt.Wd.adr{x}, Nt.Wd.adr{y}, Nt.Wd.adr{e}], s0, fs, o, found, {==},
        Inr{(O.some(Bool, Nat.is_eq(x, y), False{}, M.ne.lt(x, y, lt)), (v, (Ah0.load(own9, m, pages, x, v, K.le.trans(1n+x, y, Nat.mul(pages, Nt.Page.words()), lt, hy), hv, low9, Gv9.till.free(own9, x, y, 1n, lt, fr9)), Inr{(no, ([Nt.Wd.adr{1n+x}, Nt.Wd.adr{y}, Nt.Wd.adr{e}], (Me0.next.words(x, y, e, fx), h)))})))}, {==})

def scan.mark(+own9: Gv9.Low, s: Nt.State, +j: Nat, +q: Nat, +y: Nat, +e: Nat, +a: Nat, +i: Nat, +k: Nat, +ua: Bool, +t: A.Sh, +b: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +o: Nt.Res, +fs: List<&2, Nt.Fun>, +found: Me0.Scan.found(fs), +lt: Sp.Le(3n+q, y), +hy: Sp.Le(y, Nat.mul(Ah.State.pages(s), Nt.Page.words())), +fx: {Nt.Nat.fits(3n+q) == True{} : Bool},
  +hv: {Nt.Mem.get(Sp.State.mem(s), 2n+q) == Nt.Wd.arr{a, i, k, ua} : Nt.Wd}, +ft: {Nt.Flat.fits(i, k) == True{} : Bool}, +named: Me0.Named(ws, e, a, t, b), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +hi: Sp.Le(1n+Nat.add(Me0.Group(b), e), Nat.mul(pg, Nt.Page.words())),
  h: {Scan.run(own9, j, 3n+q, y, e, Me0.Turned(s, ws, pg, 2n+q, b, i, k, ua, e), fs) == o : Nt.Res}, +low9: Sp.Le(Gv9.Lo(own9), 2n+q), +fr9: Gv9.Till(own9, 2n+q, y)) -> {Scan.run(own9, 1n+j, 2n+q, y, e, s, fs) == o : Nt.Res}:
  match s named:
    case Nt.State{+m, +gs, +pages, +max, +oks} Tuple{at, Tuple{+la, +lb}}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +x = {2n+q : Nat}
      +v = {Nt.Wd.arr{a, i, k, ua} : Nt.Wd}
      +w = {Nt.Wd.arr{2n+b, i, k, ua} : Nt.Wd}
      +f = {Nt.Wd.flat{ws, pg} : Nt.Wd}
      +one = {Nt.Wd.num{1n} : Nt.Wd}
      +z = Nat.add(Me0.Group(b), e)
      +top = Nat.mul(pg, Nt.Page.words())
      +fz = {Ft.below(z, top, c, L.lin([Me0.Group(b), e, top], L.P{L.V{0n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (hi, Unit{}), {==})) : {Nt.Nat.fits(z) == True{} : Bool}}
      +fb = {Ft.below(2n+b, top, c, L.lin([Me0.Group(b), e, top, b], L.P{L.C{2n}, L.V{3n}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}, L.F{L.P{L.C{3n}, L.V{3n}}, L.V{1n}}], (hi, (lb, Unit{})), {==})) : {Nt.Nat.fits(2n+b) == True{} : Bool}}
      +fa = {Ft.below(a, top, c, L.lin([Me0.Group(b), e, top, a], L.V{3n}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{1n}}], (hi, (la, Unit{})), {==})) : {Nt.Nat.fits(a) == True{} : Bool}}
      +s1 = Ah.Write(s0, x, w)
      D0.fun.run(own9, Rt.Fun.tidy.scan(), j, [Nt.Wd.adr{x}, Nt.Wd.adr{y}, Nt.Wd.adr{e}], s0, fs, o, found, {==},
        Inr{(O.some(Bool, Nat.is_eq(x, y), False{}, M.ne.lt(x, y, lt)), (v, (Ah0.load(own9, m, pages, x, v, K.le.trans(1n+x, y, Nat.mul(pages, Nt.Page.words()), lt, hy), hv, low9, Gv9.till.free(own9, x, y, 1n, lt, fr9)), Inl{({==}, (A.Sh.wd(t, b),
          (Ao.fetch(s0, f, Nt.Op.run(Nt.Op.adr{}, v, Hd.any()), a, A.Sh.wd(t, b), hf, O.fit.yes(Nt.Wd.adr{a}, Nt.Nat.fits(a), fa), L.lin([Me0.Group(b), e, top, a], L.P{L.C{1n}, L.V{3n}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{1n}}], (hi, (la, Unit{})), {==}), at),
          (x, (w, (s1, ({==}, (Ao.op.at(Nt.Op.move{}, Some{v}, Me0.First.exp(A.Sh.wd(t, b)), v, Nt.Wd.adr{2n+b}, Some{w}, {==}, Me0.first.exp(t, b, fb), O.fit.yes(w, Nt.Nat.fits8(2n+b) && Nt.Flat.fits(i, k), K.and.i(Nt.Nat.fits8(2n+b), Nt.Flat.fits(i, k), Ft.eight(2n+b, top, c, L.lin([Me0.Group(b), e, top, b], L.P{L.C{3n}, L.V{3n}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}, L.F{L.P{L.C{3n}, L.V{3n}}, L.V{1n}}], (hi, (lb, Unit{})), {==})), ft))), (Ah0.store(own9, s0, x, w, K.le.trans(1n+x, y, Nat.mul(pages, Nt.Page.words()), lt, hy), low9, Gv9.till.free(own9, 2n+q, y, 1n, lt, fr9)),
            (one, (Me0.Turned(s0, ws, pg, x, b, i, k, ua, e), ({==}, (Ao.store(s1, f, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{e}}, Me0.Group.exp(Nt.Op.run(Nt.Op.adr{}, A.Sh.wd(t, b), Hd.any()))), z, one, Equal.trans(Nt.Wd, Nt.State.flat(s1), Nt.State.flat(s0), f, Ah.write.flat(s0, q, w), hf), Me0.mark.exp(t, b, e, Ak.fits.less(b, 2n+b, L.le.up(2n, b), fb), fz), hi),
              ([Nt.Wd.adr{1n+x}, Nt.Wd.adr{y}, Nt.Wd.adr{e}], (Me0.next.words(x, y, e, fx), h)))))))))))))))})))}, {==})

def Scan.less(+own9: Gv9.Low, +vs: List<&2, Nt.Wd>, +j: Nat, +q: Nat, +y: Nat, +e: Nat, +n: Nat, +pg: Nat, +pages: Nat, +fs: List<&2, Nt.Fun>) -> Type:
  @+s: Nt.State -> @+ws: List<&2, Nt.Wd> -> {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd} -> Me0.Scans(vs, 2n+q, y, e, ws, s, pages) -> Me0.Scanned(vs, q, y, e, n, ws, pg, s, Scan.run(own9, j, 2n+q, y, e, s, fs))

def scan.arr(+own9: Gv9.Low, +a: Nat, +i: Nat, +k: Nat, +ua: Bool, +t: A.Sh, +b: Nat, +rest: List<&2, Nt.Wd>, +j: Nat, +q: Nat, +y: Nat, +e: Nat, +n: Nat, +pg: Nat, +pages: Nat, +fs: List<&2, Nt.Fun>, +found: Me0.Scan.found(fs), +c: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +cy: Ft.Cap(Sp.Pages.most(), Nat.mul(pages, Nt.Page.words())),
  +hy: Sp.Le(y, Nat.mul(pages, Nt.Page.words())), +hn: Sp.Le(1n+Me0.Group(e), n), +hi: Sp.Le(Nat.add(n, e), Nat.mul(pg, Nt.Page.words())), ih: Scan.less(own9, rest, j, 1n+q, y, e, n, pg, pages, fs),
  +s: Nt.State, +ws: List<&2, Nt.Wd>, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +h: Me0.Scans(Con{Nt.Wd.arr{a, i, k, ua}, rest}, 2n+q, y, e, ws, s, pages), +ft: {Nt.Flat.fits(i, k) == True{} : Bool}, +named: Me0.Named(ws, e, a, t, b), +lb: Sp.Le(3n+b, e), +low9: Sp.Le(Gv9.Lo(own9), 2n+q), +fr9: Gv9.Till(own9, 2n+q, y)) ->
  Me0.Scanned(Con{Nt.Wd.arr{a, i, k, ua}, rest}, q, y, e, n, ws, pg, s, Scan.run(own9, 1n+j, 2n+q, y, e, s, fs)):
  +v = {Nt.Wd.arr{a, i, k, ua} : Nt.Wd}
  +lt = Me0.scans.lt(v, rest, 2n+q, y, e, ws, s, pages, h)
  +fx = {Ft.below(3n+q, Nat.mul(pages, Nt.Page.words()), cy, K.le.trans(3n+q, y, Nat.mul(pages, Nt.Page.words()), lt, hy)) : {Nt.Nat.fits(3n+q) == True{} : Bool}}
  +one = {Nt.Wd.num{1n} : Nt.Wd}
  +z = Nat.add(Me0.Group(b), e)
  +zn = {L.lin([Me0.Group(b), Me0.Group(e), n, e], L.P{L.C{1n}, L.P{L.V{0n}, L.V{3n}}}, L.P{L.V{2n}, L.V{3n}}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.V{2n}}], (Me0.group.up(b, e, K.le.trans(b, 3n+b, e, L.le.up(3n, b), lb)), (hn, Unit{})), {==}) : Sp.Le(1n+z, Nat.add(n, e))}
  +ws1 = Nt.Flat.sets(ws, z, one)
  +s1 = Me0.Turned(s, ws, pg, 2n+q, b, i, k, ua, e)
  Me0.scanned.mark(a, i, k, ua, t, b, rest, q, y, e, n, ws, pg, s, Scan.run(own9, j, 3n+q, y, e, s1, fs), Scan.run(own9, 1n+j, 2n+q, y, e, s, fs), zn, named, lt,
    +u => r => scan.mark(own9, s, j, q, y, e, a, i, k, ua, t, b, ws, pg, Nt.Res.ret{Nt.Wd.num{0n}, u}, fs, found, lt, Me0.scans.pages(Con{v, rest}, 2n+q, y, e, ws, s, pages, h, hy), fx, Me0.scans.word(v, rest, 2n+q, y, e, ws, s, pages, h), ft, named, hf, c, K.le.trans(1n+z, Nat.add(n, e), Nat.mul(pg, Nt.Page.words()), zn, hi), r, low9, fr9),
    ih(s1, ws1, Ao.flat.with(Ah.Write(s, 2n+q, Nt.Wd.arr{2n+b, i, k, ua}), Nt.Wd.flat{ws1, pg}), Me0.scans.turned(rest, q, y, e, ws, pg, s, pages, b, i, k, ua, Me0.scans.next(v, rest, 2n+q, y, e, ws, s, pages, h))))

def scan.word(+own9: Gv9.Low, +v: Nt.Wd, +rest: List<&2, Nt.Wd>, +j: Nat, +q: Nat, +y: Nat, +e: Nat, +n: Nat, +pg: Nat, +pages: Nat, +fs: List<&2, Nt.Fun>, +found: Me0.Scan.found(fs), +c: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +cy: Ft.Cap(Sp.Pages.most(), Nat.mul(pages, Nt.Page.words())),
  +hy: Sp.Le(y, Nat.mul(pages, Nt.Page.words())), +hn: Sp.Le(1n+Me0.Group(e), n), +hi: Sp.Le(Nat.add(n, e), Nat.mul(pg, Nt.Page.words())), ih: Scan.less(own9, rest, j, 1n+q, y, e, n, pg, pages, fs),
  +s: Nt.State, +ws: List<&2, Nt.Wd>, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +h: Me0.Scans(Con{v, rest}, 2n+q, y, e, ws, s, pages), o: Me0.Word.ok(v, ws, e), +low9: Sp.Le(Gv9.Lo(own9), 2n+q), +fr9: Gv9.Till(own9, 2n+q, y)) -> Me0.Scanned(Con{v, rest}, q, y, e, n, ws, pg, s, Scan.run(own9, 1n+j, 2n+q, y, e, s, fs)):
  match o:
    case Inl{+no}:
      +lt = Me0.scans.lt(v, rest, 2n+q, y, e, ws, s, pages, h)
      +fx = {Ft.below(3n+q, Nat.mul(pages, Nt.Page.words()), cy, K.le.trans(3n+q, y, Nat.mul(pages, Nt.Page.words()), lt, hy)) : {Nt.Nat.fits(3n+q) == True{} : Bool}}
      +hv = Me0.scans.word(v, rest, 2n+q, y, e, ws, s, pages, h)
      Me0.scanned.same(v, rest, q, y, e, n, ws, pg, s, Scan.run(own9, j, 3n+q, y, e, s, fs), Scan.run(own9, 1n+j, 2n+q, y, e, s, fs),
        +t => r => scan.skip(own9, s, j, 2n+q, y, e, v, Nt.Res.ret{Nt.Wd.num{0n}, t}, fs, found, lt, Me0.scans.pages(Con{v, rest}, 2n+q, y, e, ws, s, pages, h, hy), fx, hv, no, r, low9, fr9), no, hv, ih(s, ws, hf, Me0.scans.next(v, rest, 2n+q, y, e, ws, s, pages, h)))
    case Inr{Tuple{+a, Tuple{+i, Tuple{+k, Tuple{+t, Tuple{+b, Tuple{+ua, Tuple{+ev, Tuple{+ft, na0}}}}}}}}}:
      +na = {na0 : Me0.Named(ws, e, a, t, b)}
      %Equal.sym(Nt.Wd, v, Nt.Wd.arr{a, i, k, ua}, ev) : Me0.Scanned(Con{_, rest}, q, y, e, n, ws, pg, s, Scan.run(own9, 1n+j, 2n+q, y, e, s, fs))
      scan.arr(own9, a, i, k, ua, t, b, rest, j, q, y, e, n, pg, pages, fs, found, c, cy, hy, hn, hi, ih, s, ws, hf, (%ev : Me0.Scans(Con{_, rest}, 2n+q, y, e, ws, s, pages); h), ft, na, Me0.named.low(ws, e, a, t, b, na), low9, fr9)

def scan.run(+own9: Gv9.Low, vs: List<&2, Nt.Wd>, +j: Nat, +q: Nat, +y: Nat, +e: Nat, +n: Nat, +pg: Nat, +pages: Nat, +fs: List<&2, Nt.Fun>, +found: Me0.Scan.found(fs), +c: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +cy: Ft.Cap(Sp.Pages.most(), Nat.mul(pages, Nt.Page.words())),
  +hy: Sp.Le(y, Nat.mul(pages, Nt.Page.words())), +hn: Sp.Le(1n+Me0.Group(e), n), +hi: Sp.Le(Nat.add(n, e), Nat.mul(pg, Nt.Page.words())), +s: Nt.State, +ws: List<&2, Nt.Wd>, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +h: Me0.Scans(vs, 2n+q, y, e, ws, s, pages), +low9: Sp.Le(Gv9.Lo(own9), 2n+q), +fr9: Gv9.Till(own9, 2n+q, y)) ->
  Me0.Scanned(vs, q, y, e, n, ws, pg, s, Scan.run(own9, Nat.add(M.len(vs), 1n+j), 2n+q, y, e, s, fs)):
  match vs:
    case Nil{}:
      (Nil{}, (s, (Nil{}, (scan.end(own9, s, j, 2n+q, y, e, fs, found, Me0.scans.end(2n+q, y, e, ws, s, pages, h)), (Ah.shift.of(q, y, s, s, As.moves.refl(s)), (hf, (Unit{}, ({==}, Unit{}))))))))
    case Con{+v, +rest}:
      scan.word(own9, v, rest, Nat.add(M.len(rest), 1n+j), q, y, e, n, pg, pages, fs, found, c, cy, hy, hn, hi, +s1 => +ws1 => +hf1 => +h1 => scan.run(own9, rest, j, 1n+q, y, e, n, pg, pages, fs, found, c, cy, hy, hn, hi, s1, ws1, hf1, h1, K.le.succ(Gv9.Lo(own9), 2n+q, low9), Gv9.till.up(own9, 2n+q, y, 1n, fr9)), s, ws, hf, h, Me0.scans.ok(v, rest, 2n+q, y, e, ws, s, pages, h), low9, fr9)
