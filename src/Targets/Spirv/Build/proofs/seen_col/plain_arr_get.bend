# arr_get.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/arr_get.bend as Me0
import ./plain_arr_look.bend as Al0
import ./plain_gc_does.bend as D0
import ../../../../../Compiler/Runtime/proofs/arr_look.bend as Al
import ../../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Compiler/Runtime/proofs/gc_held.bend as Hd
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/arr_els.bend as Ae
import ../../../../../Compiler/Runtime/proofs/arr_push.bend as Au
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp

def Find.run(+own9: Gv9.Low, +k: Nat, +a: Nat, +t: A.Sh, +b: Nat, +j: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.array.find()}, [Nt.Wd.adr{a}, A.Sh.wd(t, b), Nt.Wd.num{j}], s, fs)

def find.go(+own9: Gv9.Low, +k: Nat, +a: Nat, +t: A.Sh, +b: Nat, +j: Nat, +q: Nat, s: Nt.State, +fs: List<&2, Nt.Fun>, +u: Nt.Res, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.find()}) == Some{Rt.Fun.array.find()} : Maybe<&2, Nt.Fun>}, +end: Nat, +ee: {A.Flat.end(Nt.State.flat(s)) == end : Nat}, +c: Ft.Cap(Sp.Pages.most(), end),
  +in: Sp.Le(Me0.Place(A.Sh.r(t), j, b), end), +fr: Sp.Le(A.Sh.r(t), end), +fit: {Nt.Nat.fits(q) == True{} : Bool}, +top: A.Is(Nt.Flat.ws(Nt.State.flat(s)), b, Nt.Wd.num{q}),
  h: Sp.Alt(Sp.And({Nat.is_eq(q, a) == True{} : Bool}, {Nt.Res.ret{Nt.Wd.adr{Me0.Place(A.Sh.r(t), j, b)}, s} == u : Nt.Res}), Sp.And({Nat.is_eq(q, a) == False{} : Bool}, {Al0.Old.run(own9, k, a, q, j, Me0.Place(A.Sh.r(t), j, b), s, fs) == u : Nt.Res}))) -> {Find.run(own9, 1n+k, a, t, b, j, s, fs) == u : Nt.Res}:
  match s h:
    case Nt.State{+mm, +gs, +pages, +max, +oks} Inl{Tuple{e, g}}:
      +s1 = {Nt.State{mm, gs, pages, max, oks} : Nt.State}
      +f = Nt.State.flat(s1)
      +r = A.Sh.r(t)
      +x = Me0.Place(r, j, b)
      +tw = A.Sh.wd(t, b)
      +hb = {Me0.sh.adr(t, b, Ft.below(b, end, c, L.lin([b, end, Nat.mul(j, r)], L.V{0n}, L.V{1n}, [L.F{L.P{L.V{2n}, L.P{L.C{3n}, L.V{0n}}}, L.V{1n}}], (in, Unit{}), {==}))) : {Nt.Op.run(Nt.Op.adr{}, tw, Hd.any()) == Some{Nt.Wd.adr{b}} : Maybe<&2, Nt.Wd>}}
      D0.fun.run(own9, Rt.Fun.array.find(), k, [Nt.Wd.adr{a}, tw, Nt.Wd.num{j}], s1, fs, u, found, {==},
        (Nt.Wd.adr{x}, (Me0.place.exp(Nt.Op.run(Nt.Op.adr{}, tw, Hd.any()), Nt.Op.run(Nt.Op.size{}, Hd.any(), tw), Some{Nt.Wd.num{j}}, r, b, j, hb, Me0.sh.size(t, b, Ft.below(r, end, c, fr)), {==}, end, c, in),
          (Nt.Wd.num{q}, (Ao.fetch(s1, f, Nt.Op.run(Nt.Op.adr{}, tw, Hd.any()), b, Nt.Wd.num{q}, {==}, hb, (%Equal.sym(Nat, A.Flat.end(f), end, ee) : Sp.Le(1n+b, _); L.lin([b, end, Nat.mul(j, r)], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.V{2n}, L.P{L.C{3n}, L.V{0n}}}, L.V{1n}}], (in, Unit{}), {==})), top),
            Inl{(Al.is.at(q, a, True{}, fit, e), (Nt.Wd.adr{x}, ({==}, g)))})))), {==})
    case Nt.State{+mm, +gs, +pages, +max, +oks} Inr{Tuple{e, g}}:
      +s1 = {Nt.State{mm, gs, pages, max, oks} : Nt.State}
      +f = Nt.State.flat(s1)
      +r = A.Sh.r(t)
      +x = Me0.Place(r, j, b)
      +tw = A.Sh.wd(t, b)
      +hb = {Me0.sh.adr(t, b, Ft.below(b, end, c, L.lin([b, end, Nat.mul(j, r)], L.V{0n}, L.V{1n}, [L.F{L.P{L.V{2n}, L.P{L.C{3n}, L.V{0n}}}, L.V{1n}}], (in, Unit{}), {==}))) : {Nt.Op.run(Nt.Op.adr{}, tw, Hd.any()) == Some{Nt.Wd.adr{b}} : Maybe<&2, Nt.Wd>}}
      D0.fun.run(own9, Rt.Fun.array.find(), k, [Nt.Wd.adr{a}, tw, Nt.Wd.num{j}], s1, fs, u, found, {==},
        (Nt.Wd.adr{x}, (Me0.place.exp(Nt.Op.run(Nt.Op.adr{}, tw, Hd.any()), Nt.Op.run(Nt.Op.size{}, Hd.any(), tw), Some{Nt.Wd.num{j}}, r, b, j, hb, Me0.sh.size(t, b, Ft.below(r, end, c, fr)), {==}, end, c, in),
          (Nt.Wd.num{q}, (Ao.fetch(s1, f, Nt.Op.run(Nt.Op.adr{}, tw, Hd.any()), b, Nt.Wd.num{q}, {==}, hb, (%Equal.sym(Nat, A.Flat.end(f), end, ee) : Sp.Le(1n+b, _); L.lin([b, end, Nat.mul(j, r)], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.V{2n}, L.P{L.C{3n}, L.V{0n}}}, L.V{1n}}], (in, Unit{}), {==})), top),
            Inr{(Al.is.at(q, a, False{}, fit, e), ([Nt.Wd.adr{a}, Nt.Wd.num{q}, Nt.Wd.num{j}, Nt.Wd.adr{x}], ({==}, g)))})))), {==})

def find.old(+own9: Gv9.Low, +k: Nat, +ds: List<&2, A.Blk>, +a: Nat, +t: A.Sh, +j: Nat, +b: Nat, +q: Nat, +ea: List<&2, A.Row()>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.find()}) == Some{Rt.Fun.array.find()} : Maybe<&2, Nt.Fun>}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))),
  +in: Sp.Le(Me0.Place(A.Sh.r(t), j, b), A.Flat.end(Nt.State.flat(s))), +fr: Sp.Le(A.Sh.r(t), A.Flat.end(Nt.State.flat(s))), +fit: {Nt.Nat.fits(q) == True{} : Bool}, +top: A.Is(Nt.Flat.ws(Nt.State.flat(s)), b, Nt.Wd.num{q}), +ne: {Nat.is_eq(q, a) == False{} : Bool},
  h: Al.Found(ds, A.Sh.r(t), ea, j, s, Al0.Old.run(own9, k, a, q, j, Me0.Place(A.Sh.r(t), j, b), s, fs))) -> Al.Found(ds, A.Sh.r(t), ea, j, s, Find.run(own9, 1n+k, a, t, b, j, s, fs)):
  Al.found.move(ds, A.Sh.r(t), ea, j, s, Al0.Old.run(own9, k, a, q, j, Me0.Place(A.Sh.r(t), j, b), s, fs), Find.run(own9, 1n+k, a, t, b, j, s, fs), find.go(own9, k, a, t, b, j, q, s, fs, Al0.Old.run(own9, k, a, q, j, Me0.Place(A.Sh.r(t), j, b), s, fs), found, A.Flat.end(Nt.State.flat(s)), {==}, c, in, fr, fit, top, Inr{(ne, {==})}), h)

def find.case(+own9: Gv9.Low, +k: Nat, +ds: List<&2, A.Blk>, +a: Nat, +t: A.Sh, +j: Nat, +b: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +ea: List<&2, A.Row()>, +w: A.Row(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.find()}) == Some{Rt.Fun.array.find()} : Maybe<&2, Nt.Fun>}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))),
  +in: Sp.Le(Me0.Place(A.Sh.r(t), j, b), A.Flat.end(Nt.State.flat(s))), +fr: Sp.Le(A.Sh.r(t), A.Flat.end(Nt.State.flat(s))), +fit: {Nt.Nat.fits(A.Olds.top(us, 2n+b)) == True{} : Bool}, +top: A.Is(Nt.Flat.ws(Nt.State.flat(s)), b, Nt.Wd.num{A.Olds.top(us, 2n+b)}), +at: {A.Vers.at(us, es, 2n+b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>},
  +get: {A.Els.get(es, j) == Some{w} : Maybe<&2, A.Row()>}, here: Al.Row.at(ds, A.Sh.r(t), w, Nt.State.flat(s), Me0.Place(A.Sh.r(t), j, b)), h: Al.Found(ds, A.Sh.r(t), ea, j, s, Al0.Old.run(own9, k, a, A.Olds.top(us, 2n+b), j, Me0.Place(A.Sh.r(t), j, b), s, fs)), e: Ae.Known(Nat.is_eq(A.Olds.top(us, 2n+b), a))) -> Al.Found(ds, A.Sh.r(t), ea, j, s, Find.run(own9, 1n+k, a, t, b, j, s, fs)):
  match e:
    case Inl{+g}:
      +x = Me0.Place(A.Sh.r(t), j, b)
      Al.found.here(ds, A.Sh.r(t), es, ea, j, w, x, s, Find.run(own9, 1n+k, a, t, b, j, s, fs), get, here, Me0.vers.top(us, es, 2n+b, a, ea, g, at), find.go(own9, k, a, t, b, j, A.Olds.top(us, 2n+b), s, fs, Nt.Res.ret{Nt.Wd.adr{x}, s}, found, A.Flat.end(Nt.State.flat(s)), {==}, c, in, fr, fit, top, Inl{(g, {==})}))
    case Inr{+g}:
      find.old(own9, k, ds, a, t, j, b, A.Olds.top(us, 2n+b), ea, s, fs, found, c, in, fr, fit, top, g, h)

def find.el(+own9: Gv9.Low, +k: Nat, +ds: List<&2, A.Blk>, +a: Nat, +t: A.Sh, +j: Nat, +b: Nat, +kb: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +ea: List<&2, A.Row()>, +w: A.Row(), +s: Nt.State, +fs: List<&2, Nt.Fun>, found: Me0.Find.found(fs), +m: Me0.Reads(ds, Nt.State.flat(s)), +steps: Sp.Le(A.Flat.end(Nt.State.flat(s)), k),
  +has: A.Dir.has(ds, b, A.Blk{t, kb, es, us}), h: Al.Block.is(A.Blk{t, kb, es, us}, b, Nt.Flat.ws(Nt.State.flat(s)), A.Dir.end(ds)), +at: {A.Vers.at(us, es, 2n+b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}, +get: {A.Els.get(es, j) == Some{w} : Maybe<&2, A.Row()>}) -> Al.Found(ds, A.Sh.r(t), ea, j, s, Find.run(own9, 1n+k, a, t, b, j, s, fs)):
  (+ff, +fo2) = found
  ((+fine, (+top, in3)), _) = h
  +els = {Me0.in3.els(t, kb, es, Nt.Flat.ws(Nt.State.flat(s)), b, in3) : A.Els.in(A.Sh.r(t), es, Nt.Flat.ws(Nt.State.flat(s)), 3n+b)}
  +fo = {Me0.fine.olds(t, kb, es, us, b, fine) : A.Olds.fine(A.Sh.r(t), us)}
  +f = Nt.State.flat(s)
  +r = A.Sh.r(t)
  +n = Nt.Flat.size(kb)
  +blk = {A.Blk{t, kb, es, us} : A.Blk}
  +x = Me0.Place(r, j, b)
  +mm = {Me0.reads.memory(ds, f, m) : Al.Memory(ds, f)}
  +links = {Me0.reads.linked(ds, f, b, blk, m, has) : A.Olds.linked(t, us, b, ds)}
  +jn = {(%Me0.fine.len(t, kb, es, us, b, fine) : Sp.Le(1n+j, _); Ae.get.lt(es, j, w, get)) : Sp.Le(1n+j, n)}
  +whole = {Me0.held.block(ds, b, t, kb, es, us, has) : Al.Held(ds, b, 3n+Nat.mul(n, r))}
  +held = {Al.held.less(ds, b, 3n+Nat.mul(n, r), x, r, L.lin([b, Nat.mul(j, r)], L.V{0n}, L.P{L.V{1n}, L.P{L.C{3n}, L.V{0n}}}, [], Unit{}, {==}), Au.place.end(r, j, n, b, jn), whole) : Al.Held(ds, x, r)}
  +here = {(Ae.els.at(r, es, Nt.Flat.ws(f), 3n+b, j, w, els, get), held) : Al.Row.at(ds, r, w, f, x)}
  +in = {Al.held.in(ds, f, x, r, x, mm, held, L.le.up(r, x)) : Sp.Le(x, A.Flat.end(f))}
  +fr = {Al.held.in(ds, f, x, r, r, mm, held, L.lin([r, x], L.V{0n}, L.P{L.V{0n}, L.V{1n}}, [], Unit{}, {==})) : Sp.Le(r, A.Flat.end(f))}
  +cap = {Me0.memory.cap(ds, f, mm) : Ft.Cap(Sp.Pages.most(), A.Flat.end(f))}
  +fitb = {Al.held.fits(ds, f, b, 3n+Nat.mul(n, r), 2n+b, mm, whole, L.le.right(2n, 3n+Nat.mul(n, r), b, {==})) : {Nt.Nat.fits(2n+b) == True{} : Bool}}
  +fitt = {Me0.top.fits(ds, f, A.Olds.top(us, 2n+b), A.Sh.wd(t, b), mm, Me0.blk.word(blk, ds, Nt.Flat.ws(f), Al.memory.in(ds, f, mm), A.Olds.top(us, 2n+b), t, b, es, links, has, Al.dir.block(ds, Nt.Flat.ws(f), b, blk, Al.memory.in(ds, f, mm), has), {==}, Me0.at.top(us, es, 2n+b))) : {Nt.Nat.fits(A.Olds.top(us, 2n+b)) == True{} : Bool}}
  find.case(own9, k, ds, a, t, j, b, es, us, ea, w, s, fs, ff, cap, in, fr, fitt, top, at, get, here,
    Al0.look(own9, k, us, ds, t, b, es, a, ea, j, w, x, s, fs, fo2, mm, fitb, links, fo, K.le.trans(1n+A.Olds.len(us), A.Flat.end(f), k, Me0.reads.few(ds, f, b, blk, m, has), steps), at, get, here), Ae.known(Nat.is_eq(A.Olds.top(us, 2n+b), a)))

def find.some(+own9: Gv9.Low, +k: Nat, +ds: List<&2, A.Blk>, +a: Nat, +t: A.Sh, +j: Nat, +b: Nat, +kb: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +ea: List<&2, A.Row()>, +s: Nt.State, +fs: List<&2, Nt.Fun>, found: Me0.Find.found(fs), +m: Me0.Reads(ds, Nt.State.flat(s)), +steps: Sp.Le(A.Flat.end(Nt.State.flat(s)), k),
  +has: A.Dir.has(ds, b, A.Blk{t, kb, es, us}), +at: {A.Vers.at(us, es, 2n+b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}, x: Hp.Ex(A.Row(), e => {A.Els.get(es, j) == Some{e} : Maybe<&2, A.Row()>})) -> Al.Found(ds, A.Sh.r(t), ea, j, s, Find.run(own9, 1n+k, a, t, b, j, s, fs)):
  (+w, get) = x
  find.el(own9, k, ds, a, t, j, b, kb, es, us, ea, w, s, fs, found, m, steps, has, Al.dir.block(ds, Nt.Flat.ws(Nt.State.flat(s)), b, A.Blk{t, kb, es, us}, Al.memory.in(ds, Nt.State.flat(s), Me0.reads.memory(ds, Nt.State.flat(s), m)), has), at, get)

def find.run(+own9: Gv9.Low, k: Nat, +ds: List<&2, A.Blk>, +a: Nat, +t: A.Sh, +j: Nat, +b: Nat, x: A.Blk, +ea: List<&2, A.Row()>, +s: Nt.State, +fs: List<&2, Nt.Fun>, found: Me0.Find.found(fs), +m: Me0.Reads(ds, Nt.State.flat(s)), steps: Sp.Le(1n+A.Flat.end(Nt.State.flat(s)), k),
  +has: A.Dir.has(ds, b, x), sh: {A.Blk.sh(x) == t : A.Sh}, +at: {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}, +lt: Sp.Le(1n+j, A.Els.len(ea))) -> Al.Found(ds, A.Sh.r(t), ea, j, s, Find.run(own9, k, a, t, b, j, s, fs)):
  match k x:
    case 0n _:
      K.ff(Al.Found(ds, A.Sh.r(t), ea, j, s, Find.run(own9, 0n, a, t, b, j, s, fs)), steps)
    case 1n+(+q) A.Blk{+u, +kb, +es, +us}:
      %sh : Al.Found(ds, A.Sh.r(_), ea, j, s, Find.run(own9, 1n+q, a, _, b, j, s, fs))
      find.some(own9, q, ds, a, u, j, b, kb, es, us, ea, s, fs, found, m, steps, has, at, Ae.get.some(es, j, (%Ae.vers.len(us, es, 2n+b, a, ea, at) : Sp.Le(1n+j, _); lt)))
    case 1n+(+q) A.Gap{_}:
      K.none.some(List<&2, A.Row()>, Al.Found(ds, A.Sh.r(t), ea, j, s, Find.run(own9, 1n+q, a, t, b, j, s, fs)), ea, at)
    case 1n+(+q) A.Log{_, _}:
      K.none.some(List<&2, A.Row()>, Al.Found(ds, A.Sh.r(t), ea, j, s, Find.run(own9, 1n+q, a, t, b, j, s, fs)), ea, at)
