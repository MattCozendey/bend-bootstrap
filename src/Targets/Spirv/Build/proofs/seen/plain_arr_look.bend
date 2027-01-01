# arr_look.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Runtime/proofs/arr_look.bend as Me0
import ./plain_gc_does.bend as D0
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/arr_els.bend as Ae
import ../../../../../Compiler/Native/proofs/view.bend as Nv

def Old.run(+own9: Ow.Own, +k: Nat, +a: Nat, +q: Nat, +j: Nat, +e: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.array.old()}, [Nt.Wd.adr{a}, Nt.Wd.num{q}, Nt.Wd.num{j}, Nt.Wd.adr{e}], s, fs)

def old.here(+own9: Ow.Own, +k: Nat, +a: Nat, +q: Nat, +j: Nat, +e: Nat, s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Me0.Old.found(fs), fit: {Nt.Nat.fits(q) == True{} : Bool}, eq: {Nat.is_eq(q, a) == True{} : Bool}) -> {Old.run(own9, 1n+k, a, q, j, e, s, fs) == Nt.Res.ret{Nt.Wd.adr{e}, s} : Nt.Res}:
  match s:
    case Nt.State{+mm, +gs, +pages, +max, +oks}:
      +s1 = {Nt.State{mm, gs, pages, max, oks} : Nt.State}
      D0.fun.run(own9, Rt.Fun.array.old(), k, [Nt.Wd.adr{a}, Nt.Wd.num{q}, Nt.Wd.num{j}, Nt.Wd.adr{e}], s1, fs, Nt.Res.ret{Nt.Wd.adr{e}, s1}, found, {==},
        Inl{(Me0.is.at(q, a, True{}, fit, eq), (Nt.Wd.adr{e}, ({==}, {==})))}, {==})

def old.step(+own9: Ow.Own, +k: Nat, +a: Nat, +q: Nat, +j: Nat, +e: Nat, +p: Nat, +i: Nat, +b: Bool, s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +n: Nat, +found: Me0.Old.found(fs), +m: Me0.Memory(ds, Nt.State.flat(s)), +held: Me0.Held(ds, q, 3n+n), eq: {Nat.is_eq(q, a) == False{} : Bool}, +eb: {Nat.is_eq(i, j) == b : Bool},
  +one: A.Is(Nt.Flat.ws(Nt.State.flat(s)), 1n+q, Nt.Wd.num{p}), +two: A.Is(Nt.Flat.ws(Nt.State.flat(s)), 2n+q, Nt.Wd.num{i})) -> {Old.run(own9, 1n+k, a, q, j, e, s, fs) == Old.run(own9, k, a, p, j, Me0.Next(b, q, e), s, fs) : Nt.Res}:
  match s:
    case Nt.State{+mm, +gs, +pages, +max, +oks}:
      +s1 = {Nt.State{mm, gs, pages, max, oks} : Nt.State}
      +f = Nt.State.flat(s1)
      +up = A.Flat.end(f)
      +args = {[Nt.Wd.adr{a}, Nt.Wd.num{q}, Nt.Wd.num{j}, Nt.Wd.adr{e}] : List<&2, Nt.Wd>}
      +f0 = {Me0.held.fits(ds, f, q, 3n+n, q, m, held, L.lin([q, n], L.V{0n}, L.P{L.P{L.C{3n}, L.V{1n}}, L.V{0n}}, [], Unit{}, {==})) : {Nt.Nat.fits(q) == True{} : Bool}}
      +f1 = {Me0.held.fits(ds, f, q, 3n+n, 1n+q, m, held, L.le.right(1n, 3n+n, q, {==})) : {Nt.Nat.fits(1n+q) == True{} : Bool}}
      +f2 = {Me0.held.fits(ds, f, q, 3n+n, 2n+q, m, held, L.le.right(2n, 3n+n, q, {==})) : {Nt.Nat.fits(2n+q) == True{} : Bool}}
      +f3 = {Me0.held.fits(ds, f, q, 3n+n, 3n+q, m, held, L.le.right(3n, 3n+n, q, K.le.add(3n, n))) : {Nt.Nat.fits(3n+q) == True{} : Bool}}
      +l2 = {Me0.held.in(ds, f, q, 3n+n, 2n+q, m, held, L.le.right(2n, 3n+n, q, {==})) : Sp.Le(2n+q, up)}
      +l3 = {Me0.held.in(ds, f, q, 3n+n, 3n+q, m, held, L.le.right(3n, 3n+n, q, K.le.add(3n, n))) : Sp.Le(3n+q, up)}
      +nx = Nt.Exp.if.run(Nt.Test.run(Nt.Test.eq{}, Nt.Wd.num{i}, Nt.Wd.num{j}), Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{3n}}, Some{Nt.Wd.num{q}}), Some{Nt.Wd.adr{e}})
      D0.fun.run(own9, Rt.Fun.array.old(), k, args, s1, fs, Old.run(own9, k, a, p, j, Me0.Next(b, q, e), s1, fs), found, {==},
        Inr{(Me0.is.at(q, a, False{}, f0, eq), (Nt.Wd.num{p}, (Ao.fetch(s1, f, Gv9.State.exp(own9, s1, Rt.Adr(1n, Rt.L(1n)), args), 1n+q, Nt.Wd.num{p}, {==}, Ao.plus(1n, q, 1n+q, L.ring([q], L.P{L.V{0n}, L.C{1n}}, L.P{L.C{1n}, L.V{0n}}, {==}, {==}), f1), l2, one),
          (Nt.Wd.num{i}, (Ao.fetch(s1, f, Gv9.State.exp(own9, s1, Rt.Adr(2n, Rt.L(1n)), args), 2n+q, Nt.Wd.num{i}, {==}, Ao.plus(2n, q, 2n+q, L.ring([q], L.P{L.V{0n}, L.C{2n}}, L.P{L.C{2n}, L.V{0n}}, {==}, {==}), f2), l3, two),
            ([Nt.Wd.adr{a}, Nt.Wd.num{p}, Nt.Wd.num{j}, Nt.Wd.adr{Me0.Next(b, q, e)}], (Ao.cons(Some{Nt.Wd.adr{a}}, Nt.Wd.adr{a}, Nt.Wds.cons(Some{Nt.Wd.num{p}}, Nt.Wds.cons(Some{Nt.Wd.num{j}}, Nt.Wds.cons(nx, Some{Nil{}}))), [Nt.Wd.num{p}, Nt.Wd.num{j}, Nt.Wd.adr{Me0.Next(b, q, e)}], {==},
              (%Equal.sym(Maybe<&2, Nt.Wd>, nx, Some{Nt.Wd.adr{Me0.Next(b, q, e)}}, Me0.next.exp(b, q, e, i, j, eb, f3)) : {Nt.Wds.cons(Some{Nt.Wd.num{p}}, Nt.Wds.cons(Some{Nt.Wd.num{j}}, Nt.Wds.cons(_, Some{Nil{}}))) == Some{[Nt.Wd.num{p}, Nt.Wd.num{j}, Nt.Wd.adr{Me0.Next(b, q, e)}]} : Maybe<&2, List<&2, Nt.Wd>>}; {==})), {==})))))))}, {==})

def look.next(+own9: Ow.Own, b: Bool, +k: Nat, +ds: List<&2, A.Blk>, +t: A.Sh, +ab: Nat, +es: List<&2, A.Row()>, +a: Nat, +ea: List<&2, A.Row()>, +j: Nat, +w: A.Row(), +e: Nat, +q: Nat, +p: Nat, +i: Nat, +x: A.Row(), +s: Nt.State, +fs: List<&2, Nt.Fun>,
  +found: Me0.Old.found(fs), +m: Me0.Memory(ds, Nt.State.flat(s)), +len: {Nv.Wds.length(x) == A.Sh.r(t) : Nat}, eq: {Nat.is_eq(q, a) == False{} : Bool}, +eb: {Nat.is_eq(i, j) == b : Bool}, +get: {A.Els.get(es, j) == Some{w} : Maybe<&2, A.Row()>}, +here: Me0.Row.at(ds, A.Sh.r(t), w, Nt.State.flat(s), e),
  h: Sp.And(A.Ent.in(A.Ent{t, ab, p, i, x}, Nt.Flat.ws(Nt.State.flat(s)), q), Me0.Held(ds, q, 3n+Nv.Wds.length(x))),
  ih: @+w2: A.Row() -> @+e2: Nat -> {A.Els.get(A.Els.set(es, i, x), j) == Some{w2} : Maybe<&2, A.Row()>} -> Me0.Row.at(ds, A.Sh.r(t), w2, Nt.State.flat(s), e2) -> Me0.Found(ds, A.Sh.r(t), ea, j, s, Old.run(own9, k, a, p, j, e2, s, fs))) ->
  Me0.Found(ds, A.Sh.r(t), ea, j, s, Old.run(own9, 1n+k, a, q, j, e, s, fs)):
  match b eb h:
    case True{} +e1 Tuple{Tuple{_, Tuple{one, Tuple{two, row}}}, +held}:
      +n = Nv.Wds.length(x)
      +g = {(%Equal.sym(Nat, i, j, K.eq.nat(i, j, e1)) : {A.Els.get(es, _) == Some{w} : Maybe<&2, A.Row()>}; get) : {A.Els.get(es, i) == Some{w} : Maybe<&2, A.Row()>}}
      Me0.found.move(ds, A.Sh.r(t), ea, j, s, Old.run(own9, k, a, p, j, 3n+q, s, fs), Old.run(own9, 1n+k, a, q, j, e, s, fs), old.step(own9, k, a, q, j, e, p, i, True{}, s, fs, ds, n, found, m, held, eq, e1, one, two),
        ih(x, 3n+q, (%K.eq.nat(i, j, e1) : {A.Els.get(A.Els.set(es, i, x), _) == Some{x} : Maybe<&2, A.Row()>}; Ae.get.same(es, i, x, w, g)), (row, (%len : Me0.Held(ds, 3n+q, _); Me0.held.less(ds, q, 3n+n, 3n+q, n, L.le.up(3n, q), L.lin([q, n], L.P{L.V{1n}, L.P{L.C{3n}, L.V{0n}}}, L.P{L.P{L.C{3n}, L.V{1n}}, L.V{0n}}, [], Unit{}, {==}), held)))))
    case False{} +e1 Tuple{Tuple{_, Tuple{one, Tuple{two, _}}}, +held}:
      Me0.found.move(ds, A.Sh.r(t), ea, j, s, Old.run(own9, k, a, p, j, e, s, fs), Old.run(own9, 1n+k, a, q, j, e, s, fs), old.step(own9, k, a, q, j, e, p, i, False{}, s, fs, ds, Nv.Wds.length(x), found, m, held, eq, e1, one, two),
        ih(w, e, Equal.trans(Maybe<&2, A.Row()>, A.Els.get(A.Els.set(es, i, x), j), A.Els.get(es, j), Some{w}, Ae.get.other(es, i, j, x, e1), get), here))

def look.case(+own9: Ow.Own, +k: Nat, +ds: List<&2, A.Blk>, +r: Nat, +es: List<&2, A.Row()>, +p: Nat, +a: Nat, +ea: List<&2, A.Row()>, +j: Nat, +w: A.Row(), +e: Nat, +u: A.Old, +rest: List<&2, A.Old>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Me0.Old.found(fs), +fit: {Nt.Nat.fits(A.Old.adr(u)) == True{} : Bool},
  +at: {A.Vers.at(Con{u, rest}, es, p, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}, +get: {A.Els.get(es, j) == Some{w} : Maybe<&2, A.Row()>}, here: Me0.Row.at(ds, r, w, Nt.State.flat(s), e), b: Ae.Known(Nat.is_eq(A.Old.adr(u), a)),
  go: {Nat.is_eq(A.Old.adr(u), a) == False{} : Bool} -> {A.Vers.at(rest, A.Els.undo(es, u), p, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>} -> Me0.Found(ds, r, ea, j, s, Old.run(own9, 1n+k, a, A.Old.adr(u), j, e, s, fs))) -> Me0.Found(ds, r, ea, j, s, Old.run(own9, 1n+k, a, A.Old.adr(u), j, e, s, fs)):
  match b:
    case Inl{+g}:
      Me0.found.here(ds, r, es, ea, j, w, e, s, Old.run(own9, 1n+k, a, A.Old.adr(u), j, e, s, fs), get, here, Ae.pick.yes(Nat.is_eq(A.Old.adr(u), a), es, A.Vers.at(rest, A.Els.undo(es, u), p, a), ea, g, at), old.here(own9, k, a, A.Old.adr(u), j, e, s, fs, found, fit, g))
    case Inr{+g}:
      go(g, Ae.pick.no(Nat.is_eq(A.Old.adr(u), a), es, A.Vers.at(rest, A.Els.undo(es, u), p, a), ea, g, at))

def look.first(+own9: Ow.Own, +k: Nat, +ds: List<&2, A.Blk>, +r: Nat, +es: List<&2, A.Row()>, +p: Nat, +a: Nat, +ea: List<&2, A.Row()>, +j: Nat, +w: A.Row(), +e: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Me0.Old.found(fs), +fit: {Nt.Nat.fits(p) == True{} : Bool},
  +get: {A.Els.get(es, j) == Some{w} : Maybe<&2, A.Row()>}, here: Me0.Row.at(ds, r, w, Nt.State.flat(s), e), h: Sp.And({p == a : Nat}, {es == ea : List<&2, A.Row()>})) -> Me0.Found(ds, r, ea, j, s, Old.run(own9, 1n+k, a, p, j, e, s, fs)):
  (g, same) = h
  Me0.found.here(ds, r, es, ea, j, w, e, s, Old.run(own9, 1n+k, a, p, j, e, s, fs), get, here, same, old.here(own9, k, a, p, j, e, s, fs, found, fit, (%g : {Nat.is_eq(p, _) == True{} : Bool}; K.eq.refl(p))))

def look(+own9: Ow.Own, k: Nat, us: List<&2, A.Old>, +ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, +es: List<&2, A.Row()>, +a: Nat, +ea: List<&2, A.Row()>, +j: Nat, +w: A.Row(), +e: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Me0.Old.found(fs), +m: Me0.Memory(ds, Nt.State.flat(s)), +fit: {Nt.Nat.fits(2n+b) == True{} : Bool},
  links: A.Olds.linked(t, us, b, ds), rows: A.Olds.fine(A.Sh.r(t), us), few: Sp.Le(1n+A.Olds.len(us), k), +at: {A.Vers.at(us, es, 2n+b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}, +get: {A.Els.get(es, j) == Some{w} : Maybe<&2, A.Row()>}, +here: Me0.Row.at(ds, A.Sh.r(t), w, Nt.State.flat(s), e)) ->
  Me0.Found(ds, A.Sh.r(t), ea, j, s, Old.run(own9, k, a, A.Olds.top(us, 2n+b), j, e, s, fs)):
  match k us links rows:
    case 0n +us0 _ _:
      K.ff(Me0.Found(ds, A.Sh.r(t), ea, j, s, Old.run(own9, 0n, a, A.Olds.top(us0, 2n+b), j, e, s, fs)), few)
    case 1n+(+q) Nil{} _ _:
      look.first(own9, q, ds, A.Sh.r(t), es, 2n+b, a, ea, j, w, e, s, fs, found, fit, get, here, Ae.vers.first(2n+b, a, es, ea, at, Ae.known(Nat.is_eq(2n+b, a))))
    case 1n+(+q) Con{A.Old{+x, +i, +v}, +rest} Tuple{lg, +more} Tuple{Tuple{+len, _}, +rows2}:
      +ent = {A.Ent{t, b, A.Olds.top(rest, 2n+b), i, v} : A.Ent}
      +ws = Nt.Flat.ws(Nt.State.flat(s))
      +h = {Me0.logs.word(ds, ws, x, ent, Me0.memory.in(ds, Nt.State.flat(s), m), lg) : Sp.And(A.Ent.in(ent, ws, x), Me0.Held(ds, x, 3n+Nv.Wds.length(v)))}
      look.case(own9, q, ds, A.Sh.r(t), es, 2n+b, a, ea, j, w, e, A.Old{x, i, v}, rest, s, fs, found, Me0.held.fits(ds, Nt.State.flat(s), x, 3n+Nv.Wds.length(v), x, m, L.snd(A.Ent.in(ent, ws, x), Me0.Held(ds, x, 3n+Nv.Wds.length(v)), h), L.le.up(3n+Nv.Wds.length(v), x)), at, get, here, Ae.known(Nat.is_eq(x, a)),
        ne => +at2 => look.next(own9, Nat.is_eq(i, j), q, ds, t, b, es, a, ea, j, w, e, x, A.Olds.top(rest, 2n+b), i, v, s, fs, found, m, len, ne, {==}, get, here, h,
          +w2 => +e2 => +g2 => +h2 => look(own9, q, rest, ds, t, b, A.Els.set(es, i, v), a, ea, j, w2, e2, s, fs, found, m, fit, more, rows2, few, at2, g2, h2)))
