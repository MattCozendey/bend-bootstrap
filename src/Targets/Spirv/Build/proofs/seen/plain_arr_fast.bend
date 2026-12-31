# arr_fast.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/arr_fast.bend as Me0
import ./plain_gc_does.bend as D0
import ./plain_arr_cell.bend as Ace0
import ../../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/arr_get.bend as Ag
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../../Compiler/Runtime/proofs/arr_look.bend as Al
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/arr_cell.bend as Ace
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/arr_els.bend as Ae
import ../../../../../Compiler/Runtime/proofs/arr_mem.bend as Am
import ../../../../../Compiler/Runtime/proofs/arr_set.bend as Ast

def slow.does(+own9: Ow.Own, s: Nt.State, +q: Nat, +w: Nt.Wd, +nn: Nt.Wd, +ii: Nt.Wd, +a: Nat, +tw: Nt.Wd, +u: Nat, +i: Nat, +fs: List<&2, Nt.Fun>, +ni: Me0.Num.is(ii, i)) -> D0.Does(own9, Me0.Read.slow(), q, Me0.Ls3(w, nn, ii, a, tw, u), s, fs, Ace0.Get.run(own9, q, w, i, s, fs)):
  match s:
    case Nt.State{_, _, _, _, _}:
      ([w, Nt.Wd.num{i}], (Ao.cons(Some{w}, w, Nt.Wds.cons(Nt.Op.run(Nt.Op.num{}, ii, Nt.Wd.none{}), Some{Nil{}}), [Nt.Wd.num{i}], {==}, Ao.cons(Nt.Op.run(Nt.Op.num{}, ii, Nt.Wd.none{}), Nt.Wd.num{i}, Some{Nil{}}, Nil{}, ni, {==})), {==}))

def head.does(+own9: Ow.Own, s: Nt.State, +q: Nat, +a: Nat, +s0: Nat, +k0: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +t: A.Sh, +b: Nat, +u: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +r: Nt.Res, +hf: {Nt.State.flat(s) == f : Nt.Wd}, +fa: {Nt.Nat.fits(a) == True{} : Bool}, +fb: {Nt.Nat.fits(b) == True{} : Bool}, +ia: Ao.In(f, a), +ib: Ao.In(f, b),
  +ha: A.Is(Nt.Flat.ws(f), a, A.Sh.wd(t, b)), +hb: A.Is(Nt.Flat.ws(f), b, Nt.Wd.num{u}), d: D0.Does(own9, Me0.Read.test(), q, Me0.Ls3(Nt.Wd.arr{a, s0, k0, ou}, nn, ii, a, A.Sh.wd(t, b), u), s, fs, r)) -> D0.Does(own9, Me0.Read.code(), q, [Nt.Wd.arr{a, s0, k0, ou}, nn, ii], s, fs, r):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s1 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +tw = A.Sh.wd(t, b)
      (Nt.Wd.adr{a}, (O.fit.yes(Nt.Wd.adr{a}, Nt.Nat.fits(a), fa), (tw, (Ao.fetch(s1, f, Some{Nt.Wd.adr{a}}, a, tw, hf, {==}, ia, ha),
        (Nt.Wd.num{u}, (Ao.fetch(s1, f, Nt.Op.run(Nt.Op.adr{}, tw, Nt.Wd.none{}), b, Nt.Wd.num{u}, hf, Ag.sh.adr(t, b, fb), ib, hb), d))))))

def test.does(+own9: Ow.Own, s: Nt.State, +q: Nat, +w: Nt.Wd, +nn: Nt.Wd, +ii: Nt.Wd, +a: Nat, +tw: Nt.Wd, +u: Nat, +fs: List<&2, Nt.Fun>, +r: Nt.Res, +fu: {Nt.Nat.fits(u) == True{} : Bool}, h: Sp.Alt(Sp.And({Nat.is_eq(u, a) == True{} : Bool}, D0.Does(own9, Me0.Read.row(), q, Me0.Ls3(w, nn, ii, a, tw, u), s, fs, r)), Sp.And({Nat.is_eq(u, a) == False{} : Bool}, D0.Does(own9, Me0.Read.slow(), q, Me0.Ls3(w, nn, ii, a, tw, u), s, fs, r)))) ->
  D0.Does(own9, Me0.Read.test(), q, Me0.Ls3(w, nn, ii, a, tw, u), s, fs, r):
  match s h:
    case Nt.State{_, _, _, _, _} Inl{Tuple{e, d}}:
      Inl{(Al.is.at(u, a, True{}, fu, e), d)}
    case Nt.State{_, _, _, _, _} Inr{Tuple{e, d}}:
      Inr{(Al.is.at(u, a, False{}, fu, e), d)}

def copy.does(+own9: Ow.Own, w: List<&2, Nt.Wd>, +xs: List<&2, Nt.Wd>, +j: Nat, +wa: Nt.Wd, +nn: Nt.Wd, +ii: Nt.Wd, +a: Nat, +k: List<&2, Word(8n)>, +r: Nat, +b: Nat, +u: Nat, +z: Nat, +h: Nat,
  +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +q: Nat,
  +lx: {Nv.Wds.length(xs) == j : Nat}, +hf: {Nt.Mem.get(m, Nt.Flat.at()) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +cm: Ft.Cap(Sp.Pages.most(), Ace.Words(pages)),
  +sum: {Nat.add(Nv.Wds.length(w), j) == r : Nat}, +one: Sp.Le(1n, r), +hi: Sp.Le(Nat.add(r, z), A.Flat.end(f)), +lo: Sp.Le(2n, h), +room: Sp.Le(Nat.add(r, h), Ace.Words(pages)), +in: A.Row.in(w, Nt.Flat.ws(f), Nat.add(j, z)), +ok: {Gv9.Puts.ok(own9, h, r) == True{} : Bool}) ->
  D0.Does(own9, Rt.Row.copy(Nv.Wds.length(w), j, Rt.L(4n), Rt.L(7n), 8n+j), q, Me0.Ls8(wa, nn, ii, a, A.Sh.wd(A.Sh{k, r, True{}}, b), u, r, z, xs), Ace.St(m, h, gs, pages, max, oks), fs,
    Nt.Res.ret{Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, h, True{}}, Ace.St(Nt.Mem.put(w, m, Nat.add(j, h)), Nat.add(r, h), gs, pages, max, oks)}):
  match w in:
    case Nil{} _:
      +pw = {Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, h, True{}} : Nt.Wd}
      +fj = {Ft.below(Nat.add(j, h), Ace.Words(pages), cm, (%Equal.sym(Nat, j, r, sum) : Sp.Le(Nat.add(_, h), Ace.Words(pages)); room)) : {Nt.Nat.fits(Nat.add(j, h)) == True{} : Bool}}
      +gp = {(%lx : {Nt.Wds.get(Nt.Wds.snoc(xs, pw), _) == Some{pw} : Maybe<&2, Nt.Wd>}; Me0.get.snoc(xs, pw)) : {Nt.Wds.get(Nt.Wds.snoc(xs, pw), j) == Some{pw} : Maybe<&2, Nt.Wd>}}
      +in1 = {K.le.trans(1n+h, Nat.add(r, h), Ace.Words(pages), L.lin([r, h], L.P{L.C{1n}, L.V{1n}}, L.P{L.V{0n}, L.V{1n}}, [L.F{L.C{1n}, L.V{0n}}], (one, Unit{}), {==}), room) : Sp.Le(1n+h, Ace.Words(pages))}
      (pw, (Ao.op.at(Nt.Op.fresh{}, Nt.Op.run(Nt.Op.move{}, A.Sh.wd(A.Sh{k, r, True{}}, b), Nt.Wd.adr{h}), Some{A.Sh.wd(A.Sh{k, r, True{}}, b)}, Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, h, False{}}, A.Sh.wd(A.Sh{k, r, True{}}, b), Some{pw},
        O.fit.yes(Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, h, False{}}, Nt.Nat.fits8(h), Ft.eight(h, Ace.Words(pages), cm, in1)), {==}, O.fit.yes(pw, Nt.Nat.fits8(h), Ft.eight(h, Ace.Words(pages), cm, in1))), (Nt.Wd.adr{Nat.add(j, h)}, (Ao.plus(h, j, Nat.add(j, h), {==}, fj), (pw, (gp,
        Equal.cong(Nat, Nt.Res, x => Nt.Res.ret{pw, Ace.St(m, x, gs, pages, max, oks)}, Nat.add(j, h), Nat.add(r, h), Equal.cong(Nat, Nat, y => Nat.add(y, h), j, r, sum))))))))
    case Con{+v, +rest} Tuple{+has, +more}:
      +n = Nv.Wds.length(rest)
      +end = A.Flat.end(f)
      +y = Nat.add(j, h)
      +m2 = Nt.Wds.set(m, y, v)
      +le = {L.le.eq(1n+Nat.add(n, j), r, sum) : Sp.Le(1n+Nat.add(n, j), r)}
      +inz = {L.lin([n, j, z, r, end], L.P{L.C{1n}, L.P{L.V{1n}, L.V{2n}}}, L.V{4n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{3n}}, L.F{L.P{L.V{3n}, L.V{2n}}, L.V{4n}}], (le, (hi, Unit{})), {==}) : Ao.In(f, Nat.add(j, z))}
      +fz = {Ft.below(Nat.add(j, z), end, c, L.lin([n, j, z, r, end], L.P{L.V{1n}, L.V{2n}}, L.V{4n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{3n}}, L.F{L.P{L.V{3n}, L.V{2n}}, L.V{4n}}], (le, (hi, Unit{})), {==})) : {Nt.Nat.fits(Nat.add(j, z)) == True{} : Bool}}
      +yb = {L.lin([n, j, h, r, Ace.Words(pages)], L.P{L.C{1n}, L.P{L.V{1n}, L.V{2n}}}, L.V{4n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{3n}}, L.F{L.P{L.V{3n}, L.V{2n}}, L.V{4n}}], (le, (room, Unit{})), {==}) : Sp.Le(1n+y, Ace.Words(pages))}
      +fy = {Ft.below(y, Ace.Words(pages), cm, K.le.trans(y, 1n+y, Ace.Words(pages), L.le.up(1n, y), yb)) : {Nt.Nat.fits(y) == True{} : Bool}}
      +y1 = {M.ne.gt(y, 1n, L.lin([h, j], L.C{2n}, L.P{L.V{1n}, L.V{0n}}, [L.F{L.C{2n}, L.V{0n}}], (lo, Unit{}), {==})) : {Nat.is_eq(y, 1n) == False{} : Bool}}
      +s0 = {Ace.St(m, h, gs, pages, max, oks) : Nt.State}
      +gv = {(%lx : {Nt.Wds.get(Nt.Wds.snoc(xs, v), _) == Some{v} : Maybe<&2, Nt.Wd>}; Me0.get.snoc(xs, v)) : {Nt.Wds.get(Nt.Wds.snoc(xs, v), j) == Some{v} : Maybe<&2, Nt.Wd>}}
      +lx2 = {Equal.trans(Nat, Nv.Wds.length(Nt.Wds.snoc(xs, v)), 1n+Nv.Wds.length(xs), 1n+j, Me0.len.snoc(xs, v), Equal.cong(Nat, Nat, x => 1n+x, Nv.Wds.length(xs), j, lx)) : {Nv.Wds.length(Nt.Wds.snoc(xs, v)) == 1n+j : Nat}}
      (v, (Ao.fetch(s0, f, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{z}, Nt.Wd.num{j}), Nat.add(j, z), v, hf, Ao.plus(z, j, Nat.add(j, z), {==}, fz), inz, has),
        (y, (v, (Ace.St(m2, h, gs, pages, max, oks), (Ace.place.to(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{h}, Nt.Wd.num{j}), y, Ao.plus(h, j, y, {==}, fy)), (gv,
          (Gv9.store.of(own9, s0, y, v, Some{Ace.St(m2, h, gs, pages, max, oks)}, Gv9.puts.at(own9, h, r, j, L.le.skip(1n, n, j, r, le), ok), Ace.store.to(Nt.Mem.has(y, pages), Nat.is_eq(y, Nt.Flat.at()), y, v, h, m, gs, pages, max, oks, K.le.lt(y, Ace.Words(pages), yb), y1)),
            copy.does(own9, rest, Nt.Wds.snoc(xs, v), 1n+j, wa, nn, ii, a, k, r, b, u, z, h, m2, gs, pages, max, oks, f, fs, q, lx2,
              Equal.trans(Nt.Wd, Nt.Mem.get(m2, Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), f, M.get.other(m, y, Nt.Flat.at(), v, y1), hf), c, cm,
              Equal.trans(Nat, Nat.add(n, 1n+j), 1n+Nat.add(n, j), r, K.add.succ(n, j), sum), one, hi, lo, room, more, ok)))))))))

def copy.hit(+own9: Ow.Own, s: Nt.State, +q: Nat, +wa: Nt.Wd, +nn: Nt.Wd, +ii: Nt.Wd, +a: Nat, +tw: Nt.Wd, +u: Nat, +r: Nat, +z: Nat, +fs: List<&2, Nt.Fun>, +o: Nt.Res, +x: Nt.Ins, +one: Sp.Le(1n, r), +most: Sp.Le(r, 8n),
  h: D0.Does(own9, Rt.Row.copy(r, 0n, Rt.L(4n), Rt.L(7n), 8n), q, Me0.Ls8(wa, nn, ii, a, tw, u, r, z, Nil{}), s, fs, o)) -> D0.Does(own9, Rt.Row.widths(Sl.Row.most(), Rt.L(6n), Rt.L(4n), Rt.L(7n), 8n, x), q, Me0.Ls8(wa, nn, ii, a, tw, u, r, z, Nil{}), s, fs, o):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      match r:
        case 0n:
          K.ff(D0.Does(own9, Rt.Row.widths(Sl.Row.most(), Rt.L(6n), Rt.L(4n), Rt.L(7n), 8n, x), q, Me0.Ls8(wa, nn, ii, a, tw, u, 0n, z, Nil{}), Nt.State{m, gs, pages, max, oks}, fs, o), one)
        case 1n:
          Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, h)})})})})})})})}
        case 2n:
          Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, h)})})})})})})}
        case 3n:
          Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, h)})})})})})}
        case 4n:
          Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, h)})})})})}
        case 5n:
          Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, h)})})})}
        case 6n:
          Inr{({==}, Inr{({==}, Inl{({==}, h)})})}
        case 7n:
          Inr{({==}, Inl{({==}, h)})}
        case 8n:
          Inl{({==}, h)}
        case 9n+(+p):
          K.ff(D0.Does(own9, Rt.Row.widths(Sl.Row.most(), Rt.L(6n), Rt.L(4n), Rt.L(7n), 8n, x), q, Me0.Ls8(wa, nn, ii, a, tw, u, 9n+p, z, Nil{}), Nt.State{m, gs, pages, max, oks}, fs, o), most)

def el.does(+own9: Ow.Own, s: Nt.State, +q: Nat, +a: Nat, +s0: Nat, +k0: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +i: Nat, +k: List<&2, Word(8n)>, +r0: Nat, +b: Nat, +u: Nat, +w: Nt.Wd, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +hf: {Nt.State.flat(s) == f : Nt.Wd}, +ni: Me0.Num.is(ii, i), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +in: Ao.In(f, Nat.add(Nat.add(i, s0), 3n+b)), +has: A.Is(Nt.Flat.ws(f), Nat.add(Nat.add(i, s0), 3n+b), w)) -> D0.Does(own9, Me0.Read.row(), q, Me0.Ls3(Nt.Wd.arr{a, s0, k0, ou}, nn, ii, a, A.Sh.wd(A.Sh{k, r0, False{}}, b), u), s, fs, Nt.Res.ret{w, s}):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s1 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +tw = A.Sh.wd(A.Sh{k, r0, False{}}, b)
      +end = A.Flat.end(f)
      +j = Nat.add(i, s0)
      +x = Nat.add(j, 3n+b)
      +le = {L.lin([i, s0, b, end], L.P{L.P{L.V{0n}, L.V{1n}}, L.P{L.C{3n}, L.V{2n}}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.P{L.P{L.V{0n}, L.V{1n}}, L.P{L.C{3n}, L.V{2n}}}}, L.V{3n}}], (in, Unit{}), {==}) : Sp.Le(x, end)}
      +fb = {Ft.below(b, end, c, L.lin([j, b, end], L.V{1n}, L.V{2n}, [L.F{L.P{L.V{0n}, L.P{L.C{3n}, L.V{1n}}}, L.V{2n}}], (le, Unit{}), {==})) : {Nt.Nat.fits(b) == True{} : Bool}}
      +f3 = {Ft.below(3n+b, end, c, L.lin([j, b, end], L.P{L.C{3n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.V{0n}, L.P{L.C{3n}, L.V{1n}}}, L.V{2n}}], (le, Unit{}), {==})) : {Nt.Nat.fits(3n+b) == True{} : Bool}}
      +fj = {Ft.below(j, end, c, L.lin([j, b, end], L.V{0n}, L.V{2n}, [L.F{L.P{L.V{0n}, L.P{L.C{3n}, L.V{1n}}}, L.V{2n}}], (le, Unit{}), {==})) : {Nt.Nat.fits(j) == True{} : Bool}}
      +f0 = {Ft.below(s0, end, c, L.lin([i, s0, b, end], L.V{1n}, L.V{3n}, [L.F{L.P{L.P{L.V{0n}, L.V{1n}}, L.P{L.C{3n}, L.V{2n}}}, L.V{3n}}], (le, Unit{}), {==})) : {Nt.Nat.fits(s0) == True{} : Bool}}
      +eb = {Nt.Op.run(Nt.Op.adr{}, tw, Nt.Wd.none{}) : Maybe<&2, Nt.Wd>}
      +e3 = {Nt.Exp.op.run(Nt.Op.plus{}, eb, Some{Nt.Wd.num{3n}}) : Maybe<&2, Nt.Wd>}
      +es = {Nt.Op.run(Nt.Op.from{}, Nt.Wd.arr{a, s0, k0, ou}, Nt.Wd.none{}) : Maybe<&2, Nt.Wd>}
      +ei = {Nt.Op.run(Nt.Op.num{}, ii, Nt.Wd.none{}) : Maybe<&2, Nt.Wd>}
      +ej = {Nt.Exp.op.run(Nt.Op.add{}, es, ei) : Maybe<&2, Nt.Wd>}
      Inr{({==}, (w, (Ao.fetch(s1, f, Nt.Exp.op.run(Nt.Op.plus{}, e3, ej), x, w, hf,
        Ao.op.at(Nt.Op.plus{}, e3, ej, Nt.Wd.adr{3n+b}, Nt.Wd.num{j}, Some{Nt.Wd.adr{x}}, Ao.op.at(Nt.Op.plus{}, eb, Some{Nt.Wd.num{3n}}, Nt.Wd.adr{b}, Nt.Wd.num{3n}, Some{Nt.Wd.adr{3n+b}}, Ag.sh.adr(A.Sh{k, r0, False{}}, b, fb), {==}, Ao.plus(b, 3n, 3n+b, {==}, f3)),
          Ao.op.at(Nt.Op.add{}, es, ei, Nt.Wd.num{s0}, Nt.Wd.num{i}, Some{Nt.Wd.num{j}}, O.fit.yes(Nt.Wd.num{s0}, Nt.Nat.fits(s0), f0), ni, Ao.add(s0, i, j, {==}, fj)), Ao.plus(3n+b, j, x, {==}, Ft.below(x, end, c, le))), in, has), (w, ({==}, {==})))))}

def Read.of(+own9: Ow.Own, +q: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +t: A.Sh, +ea: List<&2, A.Row()>, +j: Nat) -> Data:
  Hp.Ex(Nt.Res, u => Sp.And(D0.Does(own9, Me0.Read.code(), q, ls, s, fs, u), Ace0.Got(own9, t, ea, j, s, u)))

def Copied(+own9: Ow.Own, +q: Nat, +a: Nat, +s0: Nat, +k0: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +i: Nat, +k: List<&2, Word(8n)>, +r: Nat, +b: Nat, +top: Nat, +ea: List<&2, A.Row()>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res) -> Data:
  Sp.And(D0.Does(own9, Me0.Read.row(), q, Me0.Ls3(Nt.Wd.arr{a, s0, k0, ou}, nn, ii, a, A.Sh.wd(A.Sh{k, r, True{}}, b), top), s, fs, o), Ace0.Got(own9, A.Sh{k, r, True{}}, ea, Nat.add(i, s0), s, o))

def Copy.of(+own9: Ow.Own, +q: Nat, +a: Nat, +s0: Nat, +k0: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +i: Nat, +k: List<&2, Word(8n)>, +r: Nat, +b: Nat, +top: Nat, +ea: List<&2, A.Row()>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Nt.Res, o => Copied(own9, q, a, s0, k0, ou, nn, ii, i, k, r, b, top, ea, s, fs, o))

def copy.read1(+own9: Ow.Own, +q: Nat, +a: Nat, +s0: Nat, +k0: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +i: Nat, +k: List<&2, Word(8n)>, +r: Nat, +b: Nat, +top: Nat, +v: A.Row(), +ea: List<&2, A.Row()>, +m: List<&2, Nt.Wd>, +h: Nat, +rest: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>,
  +ni: Me0.Num.is(ii, i), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(Nt.State{m, Con{Nt.Wd.adr{h}, rest}, pages, max, oks}))), +get: {A.Els.get(ea, Nat.add(i, s0)) == Some{v} : Maybe<&2, A.Row()>}, +len: {Nv.Wds.length(v) == r : Nat}, +fv: A.Row.fine(v),
  +one: Sp.Le(1n, r), +most: Sp.Le(r, Sl.Row.most()), +in: A.Row.in(v, Nt.Flat.ws(Nt.State.flat(Nt.State{m, Con{Nt.Wd.adr{h}, rest}, pages, max, oks})), Nat.add(Nat.mul(Nat.add(i, s0), r), 3n+b)),
  +hz: Sp.Le(Nat.add(r, Nat.add(Nat.mul(Nat.add(i, s0), r), 3n+b)), A.Flat.end(Nt.State.flat(Nt.State{m, Con{Nt.Wd.adr{h}, rest}, pages, max, oks}))), +cm: Ft.Cap(Sp.Pages.most(), Ace.Words(pages)), +lo: Sp.Le(2n, h), +ro: Sp.Le(Nat.add(Sl.Row.most(), h), Ace.Words(pages)), +ok: {Gv9.Puts.ok(own9, h, Sl.Row.most()) == True{} : Bool}) -> Copy.of(own9, q, a, s0, k0, ou, nn, ii, i, k, r, b, top, ea, Nt.State{m, Con{Nt.Wd.adr{h}, rest}, pages, max, oks}, fs):
  +f = Nt.State.flat(Nt.State{m, Con{Nt.Wd.adr{h}, rest}, pages, max, oks})
  +end = A.Flat.end(f)
  +j = Nat.add(i, s0)
  +x = Nat.mul(j, r)
  +z = Nat.add(x, 3n+b)
  +tw = A.Sh.wd(A.Sh{k, r, True{}}, b)
  +w = {Nt.Wd.arr{a, s0, k0, ou} : Nt.Wd}
  +pw = {Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, h, True{}} : Nt.Wd}
  +s1 = {Ace.St(m, h, rest, pages, max, oks) : Nt.State}
  +s2 = {Ace.St(Nt.Mem.put(v, m, h), Nat.add(r, h), rest, pages, max, oks) : Nt.State}
  +rr = {L.lin([r, h, Ace.Words(pages)], L.P{L.V{0n}, L.V{1n}}, L.V{2n}, [L.F{L.V{0n}, L.C{8n}}, L.F{L.P{L.C{8n}, L.V{1n}}, L.V{2n}}], (most, (ro, Unit{})), {==}) : Sp.Le(Nat.add(r, h), Ace.Words(pages))}
  +lz = {L.lin([r, z, end], L.V{1n}, L.V{2n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}], (hz, Unit{}), {==}) : Sp.Le(z, end)}
  +lj = {Ace.mul.up(j, r, one) : Sp.Le(j, x)}
  +fb = {Ft.below(b, end, c, L.lin([x, b, end], L.V{1n}, L.V{2n}, [L.F{L.P{L.V{0n}, L.P{L.C{3n}, L.V{1n}}}, L.V{2n}}], (lz, Unit{}), {==})) : {Nt.Nat.fits(b) == True{} : Bool}}
  +f3 = {Ft.below(3n+b, end, c, L.lin([x, b, end], L.P{L.C{3n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.V{0n}, L.P{L.C{3n}, L.V{1n}}}, L.V{2n}}], (lz, Unit{}), {==})) : {Nt.Nat.fits(3n+b) == True{} : Bool}}
  +fx = {Ft.below(x, end, c, L.lin([x, b, end], L.V{0n}, L.V{2n}, [L.F{L.P{L.V{0n}, L.P{L.C{3n}, L.V{1n}}}, L.V{2n}}], (lz, Unit{}), {==})) : {Nt.Nat.fits(x) == True{} : Bool}}
  +fj = {Ft.below(j, end, c, L.lin([j, x, b, end], L.V{0n}, L.V{3n}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.V{1n}, L.P{L.C{3n}, L.V{2n}}}, L.V{3n}}], (lj, (lz, Unit{})), {==})) : {Nt.Nat.fits(j) == True{} : Bool}}
  +f0 = {Ft.below(s0, end, c, L.lin([i, s0, x, b, end], L.V{1n}, L.V{4n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.V{2n}, L.P{L.C{3n}, L.V{3n}}}, L.V{4n}}], (lj, (lz, Unit{})), {==})) : {Nt.Nat.fits(s0) == True{} : Bool}}
  +eb = {Nt.Op.run(Nt.Op.adr{}, tw, Nt.Wd.none{}) : Maybe<&2, Nt.Wd>}
  +e3 = {Nt.Exp.op.run(Nt.Op.plus{}, eb, Some{Nt.Wd.num{3n}}) : Maybe<&2, Nt.Wd>}
  +es = {Nt.Op.run(Nt.Op.from{}, w, Nt.Wd.none{}) : Maybe<&2, Nt.Wd>}
  +ei = {Nt.Op.run(Nt.Op.num{}, ii, Nt.Wd.none{}) : Maybe<&2, Nt.Wd>}
  +ej = {Nt.Exp.op.run(Nt.Op.add{}, es, ei) : Maybe<&2, Nt.Wd>}
  +em = {Nt.Exp.op.run(Nt.Op.mul{}, Some{Nt.Wd.num{r}}, ej) : Maybe<&2, Nt.Wd>}
  +p3 = Ao.op.at(Nt.Op.plus{}, eb, Some{Nt.Wd.num{3n}}, Nt.Wd.adr{b}, Nt.Wd.num{3n}, Some{Nt.Wd.adr{3n+b}}, Ag.sh.adr(A.Sh{k, r, True{}}, b, fb), {==}, Ao.plus(b, 3n, 3n+b, {==}, f3))
  +pj = Ao.op.at(Nt.Op.add{}, es, ei, Nt.Wd.num{s0}, Nt.Wd.num{i}, Some{Nt.Wd.num{j}}, O.fit.yes(Nt.Wd.num{s0}, Nt.Nat.fits(s0), f0), ni, Ao.add(s0, i, j, {==}, fj))
  +pm = Ao.op.at(Nt.Op.mul{}, Some{Nt.Wd.num{r}}, ej, Nt.Wd.num{r}, Nt.Wd.num{j}, Some{Nt.Wd.num{x}}, {==}, pj, Ao.mul(r, j, fx))
  +pe = Ao.op.at(Nt.Op.plus{}, e3, em, Nt.Wd.adr{3n+b}, Nt.Wd.num{x}, Some{Nt.Wd.adr{z}}, p3, pm, Ao.plus(3n+b, x, z, {==}, Ft.below(z, end, c, lz)))
  +ls = {Me0.Ls8(w, nn, ii, a, tw, top, r, z, Nil{}) : List<&2, Nt.Wd>}
  +dc = copy.does(own9, v, Nil{}, 0n, w, nn, ii, a, k, r, b, top, z, h, m, rest, pages, max, oks, f, fs, q, {==}, {==}, c, cm,
    Equal.trans(Nat, Nat.add(Nv.Wds.length(v), 0n), Nv.Wds.length(v), r, K.add.zero(Nv.Wds.length(v)), len), one, hz, lo, rr, in, Gv9.puts.less(own9, h, r, Sl.Row.most(), most, ok))
  +dr = {(%len : D0.Does(own9, Rt.Row.copy(_, 0n, Rt.L(4n), Rt.L(7n), 8n), q, ls, s1, fs, Nt.Res.ret{pw, s2}); dc) : D0.Does(own9, Rt.Row.copy(r, 0n, Rt.L(4n), Rt.L(7n), 8n), q, ls, s1, fs, Nt.Res.ret{pw, s2})}
  +dh = copy.hit(own9, s1, q, w, nn, ii, a, tw, top, r, z, fs, Nt.Res.ret{pw, s2}, Me0.Read.slow(), one, most, dr)
  +fr = Ft.below(r, Ace.Words(pages), cm, K.le.trans(r, Nat.add(r, h), Ace.Words(pages), K.le.add(r, h), rr))
  (Nt.Res.ret{pw, s2}, (Inl{({==}, (Nt.Wd.num{r}, (O.fit.yes(Nt.Wd.num{r}, Nt.Nat.fits(r), fr), (Nt.Wd.adr{z}, (pe, dh)))))}, (v, (get, (pw, (s2, (Ace0.cell.made(own9, k, v, r, h, m, rest, pages, max, oks, len, Ace.row.all(v, fv), one, most, lo, rr, Gv9.puts.less(own9, h, r, Sl.Row.most(), most, ok)), {==})))))))

def Room.of(+own9: Ow.Own, s: Nt.State) -> Data:
  Hp.Ex(List<&2, Nt.Wd>, m => Hp.Ex(Nat, h => Hp.Ex(List<&2, Nt.Wd>, rest => Hp.Ex(Nat, pages => Hp.Ex(Nat, max => Hp.Ex(List<&2, Bool>, oks =>
    Sp.And({s == Nt.State{m, Con{Nt.Wd.adr{h}, rest}, pages, max, oks} : Nt.State}, Sp.And(Ft.Cap(Sp.Pages.most(), Ace.Words(pages)), Sp.And(Sp.Le(2n, h), Sp.And(Sp.Le(Nat.add(Sl.Row.most(), h), Ace.Words(pages)), {Gv9.Puts.ok(own9, h, Sl.Row.most()) == True{} : Bool}))))))))))

def room.of(+own9: Ow.Own, s: Nt.State, +room: Ace0.Roomy(own9, s)) -> Room.of(own9, s):
  match s room:
    case Nt.State{+m, +gs, +pages, +max, +oks} Tuple{+cm, Tuple{+h, Tuple{+rest, Tuple{+eg, Tuple{+lo, Tuple{+ro, +ok}}}}}}:
      (m, (h, (rest, (pages, (max, (oks, (Equal.cong(List<&2, Nt.Wd>, Nt.State, g => Nt.State{m, g, pages, max, oks}, gs, Con{Nt.Wd.adr{h}, rest}, eg), (cm, (lo, (ro, ok))))))))))

def copy.read2(+own9: Ow.Own, +q: Nat, +a: Nat, +s0: Nat, +k0: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +i: Nat, +k: List<&2, Word(8n)>, +r: Nat, +b: Nat, +top: Nat, +v: A.Row(), +ea: List<&2, A.Row()>, s: Nt.State, +fs: List<&2, Nt.Fun>,
  +ni: Me0.Num.is(ii, i), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))), +get: {A.Els.get(ea, Nat.add(i, s0)) == Some{v} : Maybe<&2, A.Row()>}, +len: {Nv.Wds.length(v) == r : Nat}, +fv: A.Row.fine(v),
  +one: Sp.Le(1n, r), +most: Sp.Le(r, Sl.Row.most()), +in: A.Row.in(v, Nt.Flat.ws(Nt.State.flat(s)), Nat.add(Nat.mul(Nat.add(i, s0), r), 3n+b)),
  +hz: Sp.Le(Nat.add(r, Nat.add(Nat.mul(Nat.add(i, s0), r), 3n+b)), A.Flat.end(Nt.State.flat(s))), +x: Room.of(own9, s)) -> Copy.of(own9, q, a, s0, k0, ou, nn, ii, i, k, r, b, top, ea, s, fs):
  (+m, (+h, (+rest, (+pages, (+max, (+oks, (+es, (+cm, (+lo, (+ro, +ok)))))))))) = x
  +c2 = {(%es : Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(_))); c) : Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(Nt.State{m, Con{Nt.Wd.adr{h}, rest}, pages, max, oks})))}
  +in2 = {(%es : A.Row.in(v, Nt.Flat.ws(Nt.State.flat(_)), Nat.add(Nat.mul(Nat.add(i, s0), r), 3n+b)); in) : A.Row.in(v, Nt.Flat.ws(Nt.State.flat(Nt.State{m, Con{Nt.Wd.adr{h}, rest}, pages, max, oks})), Nat.add(Nat.mul(Nat.add(i, s0), r), 3n+b))}
  +hz2 = {(%es : Sp.Le(Nat.add(r, Nat.add(Nat.mul(Nat.add(i, s0), r), 3n+b)), A.Flat.end(Nt.State.flat(_))); hz) : Sp.Le(Nat.add(r, Nat.add(Nat.mul(Nat.add(i, s0), r), 3n+b)), A.Flat.end(Nt.State.flat(Nt.State{m, Con{Nt.Wd.adr{h}, rest}, pages, max, oks})))}
  Me0.tr.st(y => Copy.of(own9, q, a, s0, k0, ou, nn, ii, i, k, r, b, top, ea, y, fs), Nt.State{m, Con{Nt.Wd.adr{h}, rest}, pages, max, oks}, s, Equal.sym(Nt.State, s, Nt.State{m, Con{Nt.Wd.adr{h}, rest}, pages, max, oks}, es),
    copy.read1(own9, q, a, s0, k0, ou, nn, ii, i, k, r, b, top, v, ea, m, h, rest, pages, max, oks, fs, ni, c2, get, len, fv, one, most, in2, hz2, cm, lo, ro, ok))

def copy.read(+own9: Ow.Own, +q: Nat, +a: Nat, +s0: Nat, +k0: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +i: Nat, +k: List<&2, Word(8n)>, +r: Nat, +b: Nat, +top: Nat, +v: A.Row(), +ea: List<&2, A.Row()>, +s: Nt.State, +fs: List<&2, Nt.Fun>,
  +ni: Me0.Num.is(ii, i), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))), +get: {A.Els.get(ea, Nat.add(i, s0)) == Some{v} : Maybe<&2, A.Row()>}, +len: {Nv.Wds.length(v) == r : Nat}, +fv: A.Row.fine(v),
  +one: Sp.Le(1n, r), +most: Sp.Le(r, Sl.Row.most()), +in: A.Row.in(v, Nt.Flat.ws(Nt.State.flat(s)), Nat.add(Nat.mul(Nat.add(i, s0), r), 3n+b)),
  +hz: Sp.Le(Nat.add(r, Nat.add(Nat.mul(Nat.add(i, s0), r), 3n+b)), A.Flat.end(Nt.State.flat(s))), +room: Ace0.Roomy(own9, s)) -> Copy.of(own9, q, a, s0, k0, ou, nn, ii, i, k, r, b, top, ea, s, fs):
  copy.read2(own9, q, a, s0, k0, ou, nn, ii, i, k, r, b, top, v, ea, s, fs, ni, c, get, len, fv, one, most, in, hz, room.of(own9, s, room))

def copy.goes(+own9: Ow.Own, +q: Nat, +a: Nat, +s0: Nat, +k0: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +i: Nat, +k: List<&2, Word(8n)>, +r: Nat, +b: Nat, +kb: Nat, +es: List<&2, A.Row()>, +ea: List<&2, A.Row()>, +top: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>,
  +ni: Me0.Num.is(ii, i), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))), +ee: {es == ea : List<&2, A.Row()>}, +lt2: Sp.Le(1n+Nat.add(i, s0), A.Els.len(es)), +len: {A.Els.len(es) == Nt.Flat.size(kb) : Nat},
  +ein: A.Els.in(r, es, Nt.Flat.ws(Nt.State.flat(s)), 3n+b), +fe: A.Els.fine(r, es), +hi: Sp.Le(Nat.add(A.Block.size(r, Nt.Flat.size(kb)), b), A.Flat.end(Nt.State.flat(s))),
  sh: Sp.And(Sp.Le(1n, r), Sp.Le(r, Sl.Row.most())), g: Hp.Ex(A.Row(), v => {A.Els.get(es, Nat.add(i, s0)) == Some{v} : Maybe<&2, A.Row()>}), +room: Ace0.Roomy(own9, s)) -> Copy.of(own9, q, a, s0, k0, ou, nn, ii, i, k, r, b, top, ea, s, fs):
  (+one, +most) = sh
  (+v, get0) = g
  +j = Nat.add(i, s0)
  +n = Nt.Flat.size(kb)
  +end = A.Flat.end(Nt.State.flat(s))
  +get = {get0 : {A.Els.get(es, j) == Some{v} : Maybe<&2, A.Row()>}}
  +fine = {Ae.fine.get(r, es, j, v, fe, get) : A.Row.is(r, v)}
  +l1 = {(%len : Sp.Le(1n+j, _); lt2) : Sp.Le(1n+j, n)}
  +ml = {Am.mul.le(1n+j, n, r, l1) : Sp.Le(Nat.mul(1n+j, r), Nat.mul(n, r))}
  +hz = {L.lin([r, Nat.mul(j, r), Nat.mul(n, r), b, end], L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.C{3n}, L.V{3n}}}}, L.V{4n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.C{3n}, L.P{L.V{2n}, L.V{3n}}}, L.V{4n}}], (ml, (hi, Unit{})), {==}) :
    Sp.Le(Nat.add(r, Nat.add(Nat.mul(j, r), 3n+b)), end)}
  copy.read(own9, q, a, s0, k0, ou, nn, ii, i, k, r, b, top, v, ea, s, fs, ni, c, (%ee : {A.Els.get(_, j) == Some{v} : Maybe<&2, A.Row()>}; get),
    L.fst({Nv.Wds.length(v) == r : Nat}, A.Row.fine(v), fine), L.snd({Nv.Wds.length(v) == r : Nat}, A.Row.fine(v), fine), one, most,
    Ae.els.at(r, es, Nt.Flat.ws(Nt.State.flat(s)), 3n+b, j, v, ein, get), hz, room)

def Slow(+own9: Ow.Own, +q: Nat, +a: Nat, +s0: Nat, +k0: Nat, +ou: Bool, +i: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +t: A.Sh, +ea: List<&2, A.Row()>) -> Data:
  Ace0.Got(own9, t, ea, Nat.add(i, s0), s, Ace0.Get.run(own9, q, Nt.Wd.arr{a, s0, k0, ou}, i, s, fs))

def el.goes(+own9: Ow.Own, +q: Nat, +a: Nat, +s0: Nat, +k0: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +i: Nat, +k: List<&2, Word(8n)>, +r0: Nat, +b: Nat, +es: List<&2, A.Row()>, +ea: List<&2, A.Row()>, +top: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +hf: {Nt.State.flat(s) == f : Nt.Wd}, +ni: Me0.Num.is(ii, i), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +ee: {es == ea : List<&2, A.Row()>},
  +in: Sp.Le(1n+Nat.add(Nat.add(i, s0), 3n+b), A.Flat.end(f)), +ein: A.Els.in(1n, es, Nt.Flat.ws(f), 3n+b), +fe: A.Els.fine(1n, es), g: Hp.Ex(A.Row(), v => {A.Els.get(es, Nat.add(i, s0)) == Some{v} : Maybe<&2, A.Row()>})) ->
  Hp.Ex(Nt.Res, r => Sp.And(D0.Does(own9, Me0.Read.row(), q, Me0.Ls3(Nt.Wd.arr{a, s0, k0, ou}, nn, ii, a, A.Sh.wd(A.Sh{k, r0, False{}}, b), top), s, fs, r), Ace0.Got(own9, A.Sh{k, r0, False{}}, ea, Nat.add(i, s0), s, r))):
  (+v, get0) = g
  +get = {get0 : {A.Els.get(es, Nat.add(i, s0)) == Some{v} : Maybe<&2, A.Row()>}}
  (Nt.Res.ret{A.Row.head(v), s}, (el.does(own9, s, q, a, s0, k0, ou, nn, ii, i, k, r0, b, top, A.Row.head(v), f, fs, hf, ni, c, in, Me0.el.in(f, es, b, Nat.add(i, s0), v, ein, fe, get)), (v, ((%ee : {A.Els.get(_, Nat.add(i, s0)) == Some{v} : Maybe<&2, A.Row()>}; get), {==}))))

def top.goes(+own9: Ow.Own, +q: Nat, +a: Nat, +s0: Nat, +k0: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +i: Nat, +t: A.Sh, +b: Nat, +kb: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +ea: List<&2, A.Row()>, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +hf: {Nt.State.flat(s) == f : Nt.Wd}, +ni: Me0.Num.is(ii, i), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +is0: Al.Block.is(A.Blk{t, kb, es, us}, b, Nt.Flat.ws(f), A.Flat.end(f)), +ee: {es == ea : List<&2, A.Row()>}, +lt: Sp.Le(1n+Nat.add(i, s0), A.Els.len(ea)), +room: Ace0.Roomy(own9, s)) ->
  Hp.Ex(Nt.Res, r => Sp.And(D0.Does(own9, Me0.Read.row(), q, Me0.Ls3(Nt.Wd.arr{a, s0, k0, ou}, nn, ii, a, A.Sh.wd(t, b), A.Olds.top(us, 2n+b)), s, fs, r), Ace0.Got(own9, t, ea, Nat.add(i, s0), s, r))):
  match t:
    case A.Sh{+k, +r0, True{}}:
      ((((+fsh, (_, +len)), (+fe, _)), (_, (_, (_, +ein)))), (_, +hi)) = is0
      +j = Nat.add(i, s0)
      +lt2 = {(%Equal.sym(List<&2, A.Row()>, es, ea, ee) : Sp.Le(1n+j, A.Els.len(_)); lt) : Sp.Le(1n+j, A.Els.len(es))}
      +hf2 = {(%Equal.sym(Nt.Wd, Nt.State.flat(s), f, hf) : Sp.Le(Nat.add(A.Block.size(r0, Nt.Flat.size(kb)), b), A.Flat.end(_)); hi) : Sp.Le(Nat.add(A.Block.size(r0, Nt.Flat.size(kb)), b), A.Flat.end(Nt.State.flat(s)))}
      +ein2 = {(%Equal.sym(Nt.Wd, Nt.State.flat(s), f, hf) : A.Els.in(r0, es, Nt.Flat.ws(_), 3n+b); ein) : A.Els.in(r0, es, Nt.Flat.ws(Nt.State.flat(s)), 3n+b)}
      +c2 = {(%Equal.sym(Nt.Wd, Nt.State.flat(s), f, hf) : Ft.Cap(Sp.Pages.most(), A.Flat.end(_)); c) : Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s)))}
      copy.goes(own9, q, a, s0, k0, ou, nn, ii, i, k, r0, b, kb, es, ea, A.Olds.top(us, 2n+b), s, fs, ni, c2, ee, lt2, len, ein2, fe, hf2, Ace.sh.row(k, r0, fsh), Ae.get.some(es, j, lt2), room)
    case A.Sh{+k, +r0, False{}}:
      ((((+fsh, (_, +len)), (+fe, _)), (_, (_, (_, +ein)))), (_, +hi)) = is0
      +e1 = {Equal.cong(A.Sh, Nat, x => A.Sh.r(x), A.Sh{k, r0, False{}}, A.Sh.one(), Ace.sh.one(k, r0, fsh)) : {r0 == 1n : Nat}}
      +j = Nat.add(i, s0)
      +lt2 = {(%Equal.sym(List<&2, A.Row()>, es, ea, ee) : Sp.Le(1n+j, A.Els.len(_)); lt) : Sp.Le(1n+j, A.Els.len(es))}
      el.goes(own9, q, a, s0, k0, ou, nn, ii, i, k, r0, b, es, ea, A.Olds.top(us, 2n+b), s, f, fs, hf, ni, c, ee, Me0.el.end(es, kb, b, j, A.Flat.end(f), len, lt2, (%e1 : Sp.Le(Nat.add(A.Block.size(_, Nt.Flat.size(kb)), b), A.Flat.end(f)); hi)), (%e1 : A.Els.in(_, es, Nt.Flat.ws(f), 3n+b); ein), (%e1 : A.Els.fine(_, es); fe), Ae.get.some(es, j, lt2))

def ver.top(+own9: Ow.Own, +q: Nat, +a: Nat, +s0: Nat, +k0: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +i: Nat, +t: A.Sh, +b: Nat, +top: Nat, +ea: List<&2, A.Row()>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +fu: {Nt.Nat.fits(top) == True{} : Bool}, +e: {Nat.is_eq(top, a) == True{} : Bool},
  g: Hp.Ex(Nt.Res, r => Sp.And(D0.Does(own9, Me0.Read.row(), q, Me0.Ls3(Nt.Wd.arr{a, s0, k0, ou}, nn, ii, a, A.Sh.wd(t, b), top), s, fs, r), Ace0.Got(own9, t, ea, Nat.add(i, s0), s, r)))) -> Hp.Ex(Nt.Res, r => Sp.And(D0.Does(own9, Me0.Read.test(), q, Me0.Ls3(Nt.Wd.arr{a, s0, k0, ou}, nn, ii, a, A.Sh.wd(t, b), top), s, fs, r), Ace0.Got(own9, t, ea, Nat.add(i, s0), s, r))):
  (+r, (d, got)) = g
  (r, (test.does(own9, s, q, Nt.Wd.arr{a, s0, k0, ou}, nn, ii, a, A.Sh.wd(t, b), top, fs, r, fu, Inl{(e, d)}), got))

def ver.goes(+own9: Ow.Own, +q: Nat, +a: Nat, +s0: Nat, +k0: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +i: Nat, +t: A.Sh, +b: Nat, +kb: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +ea: List<&2, A.Row()>, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +hf: {Nt.State.flat(s) == f : Nt.Wd}, +ni: Me0.Num.is(ii, i), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +is0: Al.Block.is(A.Blk{t, kb, es, us}, b, Nt.Flat.ws(f), A.Flat.end(f)), +at: {A.Vers.at(us, es, 2n+b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}, +lt: Sp.Le(1n+Nat.add(i, s0), A.Els.len(ea)), +fu: {Nt.Nat.fits(A.Olds.top(us, 2n+b)) == True{} : Bool}, slow: Slow(own9, q, a, s0, k0, ou, i, s, fs, t, ea), +room: Ace0.Roomy(own9, s), h: Ae.Known(Nat.is_eq(A.Olds.top(us, 2n+b), a))) ->
  Hp.Ex(Nt.Res, r => Sp.And(D0.Does(own9, Me0.Read.test(), q, Me0.Ls3(Nt.Wd.arr{a, s0, k0, ou}, nn, ii, a, A.Sh.wd(t, b), A.Olds.top(us, 2n+b)), s, fs, r), Ace0.Got(own9, t, ea, Nat.add(i, s0), s, r))):
  match h:
    case Inl{+e}:
      ver.top(own9, q, a, s0, k0, ou, nn, ii, i, t, b, A.Olds.top(us, 2n+b), ea, s, fs, fu, e, top.goes(own9, q, a, s0, k0, ou, nn, ii, i, t, b, kb, es, us, ea, s, f, fs, hf, ni, c, is0, Ag.vers.top(us, es, 2n+b, a, ea, e, at), lt, room))
    case Inr{+e}:
      +u = Ace0.Get.run(own9, q, Nt.Wd.arr{a, s0, k0, ou}, i, s, fs)
      (u, (test.does(own9, s, q, Nt.Wd.arr{a, s0, k0, ou}, nn, ii, a, A.Sh.wd(t, b), A.Olds.top(us, 2n+b), fs, u, fu, Inr{(e, slow.does(own9, s, q, Nt.Wd.arr{a, s0, k0, ou}, nn, ii, a, A.Sh.wd(t, b), A.Olds.top(us, 2n+b), i, fs, ni))}), slow))

def got.head(+own9: Ow.Own, +q: Nat, +a: Nat, +s0: Nat, +k0: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +t: A.Sh, +b: Nat, +top: Nat, +j: Nat, +ea: List<&2, A.Row()>, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +hf: {Nt.State.flat(s) == f : Nt.Wd}, +fa: {Nt.Nat.fits(a) == True{} : Bool}, +fb: {Nt.Nat.fits(b) == True{} : Bool}, +ia: Ao.In(f, a), +ib: Ao.In(f, b),
  +ha: A.Is(Nt.Flat.ws(f), a, A.Sh.wd(t, b)), +hb: A.Is(Nt.Flat.ws(f), b, Nt.Wd.num{top}), g: Hp.Ex(Nt.Res, r => Sp.And(D0.Does(own9, Me0.Read.test(), q, Me0.Ls3(Nt.Wd.arr{a, s0, k0, ou}, nn, ii, a, A.Sh.wd(t, b), top), s, fs, r), Ace0.Got(own9, t, ea, j, s, r)))) -> Read.of(own9, q, [Nt.Wd.arr{a, s0, k0, ou}, nn, ii], s, fs, t, ea, j):
  (+r, (d, got)) = g
  (r, (head.does(own9, s, q, a, s0, k0, ou, nn, ii, t, b, top, f, fs, r, hf, fa, fb, ia, ib, ha, hb, d), got))

def blk.at(+own9: Ow.Own, +q: Nat, +a: Nat, +s0: Nat, +k0: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +i: Nat, +ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, +u: A.Sh, +kb: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +ea: List<&2, A.Row()>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ni: Me0.Num.is(ii, i), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))), +mm: Al.Memory(ds, Nt.State.flat(s)),
  +ist: Al.Block.is(A.Blk{t, kb, es, us}, b, Nt.Flat.ws(Nt.State.flat(s)), A.Flat.end(Nt.State.flat(s))), +at: {A.Vers.at(us, es, 2n+b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}, +lt: Sp.Le(1n+Nat.add(i, s0), A.Els.len(ea)), word: Ag.Word.at(ds, Nt.Flat.ws(Nt.State.flat(s)), a, A.Sh.wd(t, b)), slow: Slow(own9, q, a, s0, k0, ou, i, s, fs, t, ea), +room: Ace0.Roomy(own9, s), bl: Ast.Block.of(Nt.State.flat(s), ds, u, b, kb, es, us, a, ea)) -> Read.of(own9, q, [Nt.Wd.arr{a, s0, k0, ou}, nn, ii], s, fs, t, ea, Nat.add(i, s0)):
  (+ha, held0) = word
  (_, (_, (_, (_, (+top, (_, (+hi, fu0))))))) = bl
  +fu = {fu0 : {Nt.Nat.fits(A.Olds.top(us, 2n+b)) == True{} : Bool}}
  +held = {held0 : Al.Held(ds, a, 1n)}
  +f = Nt.State.flat(s)
  +end = A.Flat.end(f)
  +ina = {Al.held.in(ds, f, a, 1n, 1n+a, mm, held, K.le.refl(1n+a)) : Sp.Le(1n+a, end)}
  got.head(own9, q, a, s0, k0, ou, nn, ii, t, b, A.Olds.top(us, 2n+b), Nat.add(i, s0), ea, s, f, fs, {==}, Ft.below(a, end, c, K.le.trans(a, 1n+a, end, L.le.up(1n, a), ina)), Ft.below(b, end, c, K.le.trans(b, 3n+b, end, L.le.up(3n, b), hi)), ina, K.le.trans(1n+b, 3n+b, end, L.le.up(2n, 1n+b), hi), ha, top,
    ver.goes(own9, q, a, s0, k0, ou, nn, ii, i, t, b, kb, es, us, ea, s, f, fs, {==}, ni, c, ist, at, lt, fu, slow, room, Ae.known(Nat.is_eq(A.Olds.top(us, 2n+b), a))))

def blk.goes(+own9: Ow.Own, +q: Nat, +a: Nat, +s0: Nat, +k0: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +i: Nat, +ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, x: A.Blk, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ni: Me0.Num.is(ii, i), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))), +flat: A.Flat.is(Nt.State.flat(s), ds, max),
  +has: A.Dir.has(ds, b, x), +sh: {A.Blk.sh(x) == t : A.Sh}, +at: {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}, +lt: Sp.Le(1n+Nat.add(i, s0), A.Els.len(ea)), +word: Ag.Word.at(ds, Nt.Flat.ws(Nt.State.flat(s)), a, A.Sh.wd(t, b)), slow: Slow(own9, q, a, s0, k0, ou, i, s, fs, t, ea), +room: Ace0.Roomy(own9, s)) -> Read.of(own9, q, [Nt.Wd.arr{a, s0, k0, ou}, nn, ii], s, fs, t, ea, Nat.add(i, s0)):
  match x:
    case A.Blk{+u, +kb, +es, +us}:
      +f = Nt.State.flat(s)
      +end = A.Flat.end(f)
      +e = {Equal.sym(A.Sh, u, t, sh) : {t == u : A.Sh}}
      +rd = {Ag.flat.reads(ds, f, max, c, flat) : Ag.Reads(ds, f)}
      +mm = {Ag.reads.memory(ds, f, rd) : Al.Memory(ds, f)}
      +is0 = {Ag.dir.is(ds, f, max, b, A.Blk{u, kb, es, us}, flat, has) : Al.Block.is(A.Blk{u, kb, es, us}, b, Nt.Flat.ws(f), end)}
      +ist = {(%sh : Al.Block.is(A.Blk{_, kb, es, us}, b, Nt.Flat.ws(f), end); is0) : Al.Block.is(A.Blk{t, kb, es, us}, b, Nt.Flat.ws(f), end)}
      blk.at(own9, q, a, s0, k0, ou, nn, ii, i, ds, t, b, u, kb, es, us, ea, s, fs, ni, c, mm, ist, at, lt, word, slow, room, Ast.block.of(f, ds, u, b, kb, es, us, a, ea, has, at, rd, is0))
    case A.Gap{+n}:
      K.none.some(List<&2, A.Row()>, Read.of(own9, q, [Nt.Wd.arr{a, s0, k0, ou}, nn, ii], s, fs, t, ea, Nat.add(i, s0)), ea, at)
    case A.Log{+n, +vs}:
      K.none.some(List<&2, A.Row()>, Read.of(own9, q, [Nt.Wd.arr{a, s0, k0, ou}, nn, ii], s, fs, t, ea, Nat.add(i, s0)), ea, at)

def read.run(+own9: Ow.Own, +q: Nat, +a: Nat, +s0: Nat, +k0: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +i: Nat, +ds: List<&2, A.Blk>, +t: A.Sh, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Ace.Get.found(fs), +ni: Me0.Num.is(ii, i), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))), +flat: A.Flat.is(Nt.State.flat(s), ds, max),
  +sees: A.Dir.sees(ds, a, t, ea), +lt: Sp.Le(1n+Nat.add(i, s0), A.Els.len(ea)), +room: Ace0.Roomy(own9, s), +steps: Sp.Le(10n+A.Flat.end(Nt.State.flat(s)), q)) -> Read.of(own9, q, [Nt.Wd.arr{a, s0, k0, ou}, nn, ii], s, fs, t, ea, Nat.add(i, s0)):
  (+b, (+x, (+has, (+sh, +at)))) = sees
  +slow = {Ace0.get.run(own9, q, a, s0, k0, ou, i, ds, t, ea, max, s, fs, found, c, flat, sees, lt, room, steps) : Slow(own9, q, a, s0, k0, ou, i, s, fs, t, ea)}
  +f = Nt.State.flat(s)
  +ws = Nt.Flat.ws(f)
  +rd = {Ag.flat.reads(ds, f, max, c, flat) : Ag.Reads(ds, f)}
  +in = {Al.memory.in(ds, f, Ag.reads.memory(ds, f, rd)) : A.Dir.in(ds, ws)}
  blk.goes(own9, q, a, s0, k0, ou, nn, ii, i, ds, t, b, x, ea, max, s, fs, ni, c, flat, has, sh, at, lt, Ag.blk.word(x, ds, ws, in, a, t, b, ea, Ag.reads.linked(ds, f, b, x, rd, has), has, Al.dir.block(ds, ws, b, x, in, has), sh, at), slow, room)
