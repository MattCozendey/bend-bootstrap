# arrays: the element of a flat array, without a call
# ===================================================
#
# Rt.tree.at reads the newest version of an array of scalars by itself. It gives what
# Rt.array.get gives.

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_num.bend as Gn
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./arr_spec.bend as A
import ./arr_els.bend as Ae
import ./arr_ops.bend as Ao
import ./arr_look.bend as Al
import ./arr_get.bend as Ag
import ./arr_cell.bend as Ace
import ./arr_set.bend as Ast

# The code
# --------

def Read.code() -> Nt.Ins:
  Rt.Tree.read(Rt.L(0n), Rt.L(2n), 3n)

def Read.slow() -> Nt.Ins:
  Rt.Go(Sl.Rt.array.get(), [Rt.L(0n), Sl.Exp.num(Rt.L(2n))])

def Read.el() -> Nt.Ins:
  Rt.Get(Rt.Plus(Rt.Plus(Rt.Shape.block(Rt.L(4n)), Rt.N(3n)), Rt.Add(Rt.Op1(Nt.Op.from{}, Rt.L(0n)), Sl.Exp.num(Rt.L(2n)))), Nt.Ins.ret{Rt.L(6n)})

def Read.row() -> Nt.Ins:
  Rt.If1(Nt.Test.data{}, Rt.L(4n), Read.slow(), Read.el())

# the test whether the version a is the newest one of its block
def Read.test() -> Nt.Ins:
  Rt.Eq(Rt.Adr(0n, Rt.L(5n)), Rt.L(3n), Read.row(), Read.slow())

# the word is the number i
def Num.is(+ii: Nt.Wd, +i: Nat) -> Data:
  {Nt.Op.run(Nt.Op.num{}, ii, Nt.Wd.none{}) == Some{Nt.Wd.num{i}} : Maybe<&2, Nt.Wd>}

def Ls3(+w: Nt.Wd, +nn: Nt.Wd, +ii: Nt.Wd, +a: Nat, +tw: Nt.Wd, +u: Nat) -> List<&2, Nt.Wd>:
  [w, nn, ii, Nt.Wd.adr{a}, tw, Nt.Wd.num{u}]

def slow.does(s: Nt.State, +q: Nat, +w: Nt.Wd, +nn: Nt.Wd, +ii: Nt.Wd, +a: Nat, +tw: Nt.Wd, +u: Nat, +i: Nat, +fs: List<&2, Nt.Fun>, +ni: Num.is(ii, i)) -> D.Does(Read.slow(), q, Ls3(w, nn, ii, a, tw, u), s, fs, Ace.Get.run(q, w, i, s, fs)):
  match s:
    case Nt.State{_, _, _, _, _}:
      ([w, Nt.Wd.num{i}], (Ao.cons(Some{w}, w, Nt.Wds.cons(Nt.Op.run(Nt.Op.num{}, ii, Nt.Wd.none{}), Some{Nil{}}), [Nt.Wd.num{i}], {==}, Ao.cons(Nt.Op.run(Nt.Op.num{}, ii, Nt.Wd.none{}), Nt.Wd.num{i}, Some{Nil{}}, Nil{}, ni, {==})), {==}))

# the first words that the code gets
def head.does(s: Nt.State, +q: Nat, +a: Nat, +s0: Nat, +k0: Nat, +nn: Nt.Wd, +ii: Nt.Wd, +t: A.Sh, +b: Nat, +u: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +r: Nt.Res, +hf: {Nt.State.flat(s) == f : Nt.Wd}, +fa: {Nt.Nat.fits(a) == True{} : Bool}, +fb: {Nt.Nat.fits(b) == True{} : Bool}, +ia: Ao.In(f, a), +ib: Ao.In(f, b),
  +ha: A.Is(Nt.Flat.ws(f), a, A.Sh.wd(t, b)), +hb: A.Is(Nt.Flat.ws(f), b, Nt.Wd.num{u}), d: D.Does(Read.test(), q, Ls3(Nt.Wd.arr{a, s0, k0}, nn, ii, a, A.Sh.wd(t, b), u), s, fs, r)) -> D.Does(Read.code(), q, [Nt.Wd.arr{a, s0, k0}, nn, ii], s, fs, r):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s1 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +tw = A.Sh.wd(t, b)
      (Nt.Wd.adr{a}, (O.fit.yes(Nt.Wd.adr{a}, Nt.Nat.fits(a), fa), (tw, (Ao.fetch(s1, f, Some{Nt.Wd.adr{a}}, a, tw, hf, {==}, ia, ha),
        (Nt.Wd.num{u}, (Ao.fetch(s1, f, Nt.Op.run(Nt.Op.adr{}, tw, Nt.Wd.none{}), b, Nt.Wd.num{u}, hf, Ag.sh.adr(t, b, fb), ib, hb), d))))))

def test.does(s: Nt.State, +q: Nat, +w: Nt.Wd, +nn: Nt.Wd, +ii: Nt.Wd, +a: Nat, +tw: Nt.Wd, +u: Nat, +fs: List<&2, Nt.Fun>, +r: Nt.Res, +fu: {Nt.Nat.fits(u) == True{} : Bool}, h: Sp.Alt(Sp.And({Nat.is_eq(u, a) == True{} : Bool}, D.Does(Read.row(), q, Ls3(w, nn, ii, a, tw, u), s, fs, r)), Sp.And({Nat.is_eq(u, a) == False{} : Bool}, D.Does(Read.slow(), q, Ls3(w, nn, ii, a, tw, u), s, fs, r)))) ->
  D.Does(Read.test(), q, Ls3(w, nn, ii, a, tw, u), s, fs, r):
  match s h:
    case Nt.State{_, _, _, _, _} Inl{Tuple{e, d}}:
      Inl{(Al.is.at(u, a, True{}, fu, e), d)}
    case Nt.State{_, _, _, _, _} Inr{Tuple{e, d}}:
      Inr{(Al.is.at(u, a, False{}, fu, e), d)}

# a block of rows
def row.does(s: Nt.State, +q: Nat, +w: Nt.Wd, +nn: Nt.Wd, +ii: Nt.Wd, +a: Nat, +k: List<&2, Word(8n)>, +r0: Nat, +b: Nat, +u: Nat, +fs: List<&2, Nt.Fun>, +r: Nt.Res, d: D.Does(Read.slow(), q, Ls3(w, nn, ii, a, A.Sh.wd(A.Sh{k, r0, True{}}, b), u), s, fs, r)) ->
  D.Does(Read.row(), q, Ls3(w, nn, ii, a, A.Sh.wd(A.Sh{k, r0, True{}}, b), u), s, fs, r):
  match s:
    case Nt.State{_, _, _, _, _}:
      Inl{({==}, d)}

# a block of scalars
def el.does(s: Nt.State, +q: Nat, +a: Nat, +s0: Nat, +k0: Nat, +nn: Nt.Wd, +ii: Nt.Wd, +i: Nat, +k: List<&2, Word(8n)>, +r0: Nat, +b: Nat, +u: Nat, +w: Nt.Wd, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +hf: {Nt.State.flat(s) == f : Nt.Wd}, +ni: Num.is(ii, i), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +in: Ao.In(f, Nat.add(Nat.add(i, s0), 3n+b)), +has: A.Is(Nt.Flat.ws(f), Nat.add(Nat.add(i, s0), 3n+b), w)) -> D.Does(Read.row(), q, Ls3(Nt.Wd.arr{a, s0, k0}, nn, ii, a, A.Sh.wd(A.Sh{k, r0, False{}}, b), u), s, fs, Nt.Res.ret{w, s}):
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
      +es = {Nt.Op.run(Nt.Op.from{}, Nt.Wd.arr{a, s0, k0}, Nt.Wd.none{}) : Maybe<&2, Nt.Wd>}
      +ei = {Nt.Op.run(Nt.Op.num{}, ii, Nt.Wd.none{}) : Maybe<&2, Nt.Wd>}
      +ej = {Nt.Exp.op.run(Nt.Op.add{}, es, ei) : Maybe<&2, Nt.Wd>}
      Inr{({==}, (w, (Ao.fetch(s1, f, Nt.Exp.op.run(Nt.Op.plus{}, e3, ej), x, w, hf,
        Ao.op.at(Nt.Op.plus{}, e3, ej, Nt.Wd.adr{3n+b}, Nt.Wd.num{j}, Some{Nt.Wd.adr{x}}, Ao.op.at(Nt.Op.plus{}, eb, Some{Nt.Wd.num{3n}}, Nt.Wd.adr{b}, Nt.Wd.num{3n}, Some{Nt.Wd.adr{3n+b}}, Ag.sh.adr(A.Sh{k, r0, False{}}, b, fb), {==}, Ao.plus(b, 3n, 3n+b, {==}, f3)),
          Ao.op.at(Nt.Op.add{}, es, ei, Nt.Wd.num{s0}, Nt.Wd.num{i}, Some{Nt.Wd.num{j}}, O.fit.yes(Nt.Wd.num{s0}, Nt.Nat.fits(s0), f0), ni, Ao.add(s0, i, j, {==}, fj)), Ao.plus(3n+b, j, x, {==}, Ft.below(x, end, c, le))), in, has), (w, ({==}, {==})))))}

# What the code gives
# -------------------

def Read.of(+q: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +t: A.Sh, +ea: List<&2, A.Row()>, +j: Nat) -> Data:
  Hp.Ex(Nt.Res, u => Sp.And(D.Does(Read.code(), q, ls, s, fs, u), Ace.Got(t, ea, j, s, u)))

def one.in(v: A.Row(), +ws: List<&2, Nt.Wd>, +x: Nat, len: {List.length(&2, Nt.Wd, v) == 1n : Nat}, in: A.Row.in(v, ws, x)) -> A.Is(ws, x, A.Row.head(v)):
  match v in:
    case Nil{} _:
      K.ff(A.Is(ws, x, A.Row.head(Nil{})), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 1n), 0n, 1n, len))
    case Con{+w, _} Tuple{h, _}:
      h

# the element j of a block of scalars
def el.in(+f: Nt.Wd, +es: List<&2, A.Row()>, +b: Nat, +j: Nat, +v: A.Row(), +in: A.Els.in(1n, es, Nt.Flat.ws(f), 3n+b), +fe: A.Els.fine(1n, es), +get: {A.Els.get(es, j) == Some{v} : Maybe<&2, A.Row()>}) -> A.Is(Nt.Flat.ws(f), Nat.add(j, 3n+b), A.Row.head(v)):
  one.in(v, Nt.Flat.ws(f), Nat.add(j, 3n+b), Ast.set.len(1n, v, Ae.fine.get(1n, es, j, v, fe, get)), (%Gn.mul.one(j) : A.Row.in(v, Nt.Flat.ws(f), Nat.add(_, 3n+b)); Ae.els.at(1n, es, Nt.Flat.ws(f), 3n+b, j, v, in, get)))

def el.end(+es: List<&2, A.Row()>, +kb: Nat, +b: Nat, +j: Nat, +end: Nat, +len: {A.Els.len(es) == Nt.Flat.size(kb) : Nat}, +lt: Sp.Le(1n+j, A.Els.len(es)), +hi: Sp.Le(Nat.add(A.Block.size(1n, Nt.Flat.size(kb)), b), end)) -> Sp.Le(1n+Nat.add(j, 3n+b), end):
  +n = Nt.Flat.size(kb)
  +l1 = {(%len : Sp.Le(1n+j, _); lt) : Sp.Le(1n+j, n)}
  +h1 = {(%Gn.mul.one(n) : Sp.Le(3n+Nat.add(_, b), end); hi) : Sp.Le(3n+Nat.add(n, b), end)}
  L.lin([j, b, n, end], L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.C{3n}, L.V{1n}}}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.F{L.P{L.C{3n}, L.P{L.V{2n}, L.V{1n}}}, L.V{3n}}], (l1, (h1, Unit{})), {==})

def Slow(+q: Nat, +a: Nat, +s0: Nat, +k0: Nat, +i: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +t: A.Sh, +ea: List<&2, A.Row()>) -> Data:
  Ace.Got(t, ea, Nat.add(i, s0), s, Ace.Get.run(q, Nt.Wd.arr{a, s0, k0}, i, s, fs))

def el.goes(+q: Nat, +a: Nat, +s0: Nat, +k0: Nat, +nn: Nt.Wd, +ii: Nt.Wd, +i: Nat, +k: List<&2, Word(8n)>, +r0: Nat, +b: Nat, +kb: Nat, +es: List<&2, A.Row()>, +ea: List<&2, A.Row()>, +top: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +hf: {Nt.State.flat(s) == f : Nt.Wd}, +ni: Num.is(ii, i), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +ee: {es == ea : List<&2, A.Row()>},
  +in: Sp.Le(1n+Nat.add(Nat.add(i, s0), 3n+b), A.Flat.end(f)), +ein: A.Els.in(1n, es, Nt.Flat.ws(f), 3n+b), +fe: A.Els.fine(1n, es), g: Hp.Ex(A.Row(), v => {A.Els.get(es, Nat.add(i, s0)) == Some{v} : Maybe<&2, A.Row()>})) ->
  Hp.Ex(Nt.Res, r => Sp.And(D.Does(Read.row(), q, Ls3(Nt.Wd.arr{a, s0, k0}, nn, ii, a, A.Sh.wd(A.Sh{k, r0, False{}}, b), top), s, fs, r), Ace.Got(A.Sh{k, r0, False{}}, ea, Nat.add(i, s0), s, r))):
  (+v, get0) = g
  +get = {get0 : {A.Els.get(es, Nat.add(i, s0)) == Some{v} : Maybe<&2, A.Row()>}}
  (Nt.Res.ret{A.Row.head(v), s}, (el.does(s, q, a, s0, k0, nn, ii, i, k, r0, b, top, A.Row.head(v), f, fs, hf, ni, c, in, el.in(f, es, b, Nat.add(i, s0), v, ein, fe, get)), (v, ((%ee : {A.Els.get(_, Nat.add(i, s0)) == Some{v} : Maybe<&2, A.Row()>}; get), {==}))))

# the version a is the newest one of its block
def top.goes(+q: Nat, +a: Nat, +s0: Nat, +k0: Nat, +nn: Nt.Wd, +ii: Nt.Wd, +i: Nat, +t: A.Sh, +b: Nat, +kb: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +ea: List<&2, A.Row()>, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +hf: {Nt.State.flat(s) == f : Nt.Wd}, +ni: Num.is(ii, i), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +is0: Al.Block.is(A.Blk{t, kb, es, us}, b, Nt.Flat.ws(f), A.Flat.end(f)), +ee: {es == ea : List<&2, A.Row()>}, +lt: Sp.Le(1n+Nat.add(i, s0), A.Els.len(ea)), slow: Slow(q, a, s0, k0, i, s, fs, t, ea)) ->
  Hp.Ex(Nt.Res, r => Sp.And(D.Does(Read.row(), q, Ls3(Nt.Wd.arr{a, s0, k0}, nn, ii, a, A.Sh.wd(t, b), A.Olds.top(us, 2n+b)), s, fs, r), Ace.Got(t, ea, Nat.add(i, s0), s, r))):
  match t:
    case A.Sh{+k, +r0, True{}}:
      +u = Ace.Get.run(q, Nt.Wd.arr{a, s0, k0}, i, s, fs)
      (u, (row.does(s, q, Nt.Wd.arr{a, s0, k0}, nn, ii, a, k, r0, b, A.Olds.top(us, 2n+b), fs, u, slow.does(s, q, Nt.Wd.arr{a, s0, k0}, nn, ii, a, A.Sh.wd(A.Sh{k, r0, True{}}, b), A.Olds.top(us, 2n+b), i, fs, ni)), slow))
    case A.Sh{+k, +r0, False{}}:
      ((((+fsh, (_, +len)), (+fe, _)), (_, (_, (_, +ein)))), (_, +hi)) = is0
      +e1 = {Equal.cong(A.Sh, Nat, x => A.Sh.r(x), A.Sh{k, r0, False{}}, A.Sh.one(), Ace.sh.one(k, r0, fsh)) : {r0 == 1n : Nat}}
      +j = Nat.add(i, s0)
      +lt2 = {(%Equal.sym(List<&2, A.Row()>, es, ea, ee) : Sp.Le(1n+j, A.Els.len(_)); lt) : Sp.Le(1n+j, A.Els.len(es))}
      el.goes(q, a, s0, k0, nn, ii, i, k, r0, b, kb, es, ea, A.Olds.top(us, 2n+b), s, f, fs, hf, ni, c, ee, el.end(es, kb, b, j, A.Flat.end(f), len, lt2, (%e1 : Sp.Le(Nat.add(A.Block.size(_, Nt.Flat.size(kb)), b), A.Flat.end(f)); hi)), (%e1 : A.Els.in(_, es, Nt.Flat.ws(f), 3n+b); ein), (%e1 : A.Els.fine(_, es); fe), Ae.get.some(es, j, lt2))

def ver.top(+q: Nat, +a: Nat, +s0: Nat, +k0: Nat, +nn: Nt.Wd, +ii: Nt.Wd, +i: Nat, +t: A.Sh, +b: Nat, +top: Nat, +ea: List<&2, A.Row()>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +fu: {Nt.Nat.fits(top) == True{} : Bool}, +e: {Nat.is_eq(top, a) == True{} : Bool},
  g: Hp.Ex(Nt.Res, r => Sp.And(D.Does(Read.row(), q, Ls3(Nt.Wd.arr{a, s0, k0}, nn, ii, a, A.Sh.wd(t, b), top), s, fs, r), Ace.Got(t, ea, Nat.add(i, s0), s, r)))) -> Hp.Ex(Nt.Res, r => Sp.And(D.Does(Read.test(), q, Ls3(Nt.Wd.arr{a, s0, k0}, nn, ii, a, A.Sh.wd(t, b), top), s, fs, r), Ace.Got(t, ea, Nat.add(i, s0), s, r))):
  (+r, (d, got)) = g
  (r, (test.does(s, q, Nt.Wd.arr{a, s0, k0}, nn, ii, a, A.Sh.wd(t, b), top, fs, r, fu, Inl{(e, d)}), got))

# the version a, which may be the newest one or not
def ver.goes(+q: Nat, +a: Nat, +s0: Nat, +k0: Nat, +nn: Nt.Wd, +ii: Nt.Wd, +i: Nat, +t: A.Sh, +b: Nat, +kb: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +ea: List<&2, A.Row()>, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +hf: {Nt.State.flat(s) == f : Nt.Wd}, +ni: Num.is(ii, i), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +is0: Al.Block.is(A.Blk{t, kb, es, us}, b, Nt.Flat.ws(f), A.Flat.end(f)), +at: {A.Vers.at(us, es, 2n+b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}, +lt: Sp.Le(1n+Nat.add(i, s0), A.Els.len(ea)), +fu: {Nt.Nat.fits(A.Olds.top(us, 2n+b)) == True{} : Bool}, slow: Slow(q, a, s0, k0, i, s, fs, t, ea), h: Ae.Known(Nat.is_eq(A.Olds.top(us, 2n+b), a))) ->
  Hp.Ex(Nt.Res, r => Sp.And(D.Does(Read.test(), q, Ls3(Nt.Wd.arr{a, s0, k0}, nn, ii, a, A.Sh.wd(t, b), A.Olds.top(us, 2n+b)), s, fs, r), Ace.Got(t, ea, Nat.add(i, s0), s, r))):
  match h:
    case Inl{+e}:
      ver.top(q, a, s0, k0, nn, ii, i, t, b, A.Olds.top(us, 2n+b), ea, s, fs, fu, e, top.goes(q, a, s0, k0, nn, ii, i, t, b, kb, es, us, ea, s, f, fs, hf, ni, c, is0, Ag.vers.top(us, es, 2n+b, a, ea, e, at), lt, slow))
    case Inr{+e}:
      +u = Ace.Get.run(q, Nt.Wd.arr{a, s0, k0}, i, s, fs)
      (u, (test.does(s, q, Nt.Wd.arr{a, s0, k0}, nn, ii, a, A.Sh.wd(t, b), A.Olds.top(us, 2n+b), fs, u, fu, Inr{(e, slow.does(s, q, Nt.Wd.arr{a, s0, k0}, nn, ii, a, A.Sh.wd(t, b), A.Olds.top(us, 2n+b), i, fs, ni))}), slow))

def got.head(+q: Nat, +a: Nat, +s0: Nat, +k0: Nat, +nn: Nt.Wd, +ii: Nt.Wd, +t: A.Sh, +b: Nat, +top: Nat, +j: Nat, +ea: List<&2, A.Row()>, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +hf: {Nt.State.flat(s) == f : Nt.Wd}, +fa: {Nt.Nat.fits(a) == True{} : Bool}, +fb: {Nt.Nat.fits(b) == True{} : Bool}, +ia: Ao.In(f, a), +ib: Ao.In(f, b),
  +ha: A.Is(Nt.Flat.ws(f), a, A.Sh.wd(t, b)), +hb: A.Is(Nt.Flat.ws(f), b, Nt.Wd.num{top}), g: Hp.Ex(Nt.Res, r => Sp.And(D.Does(Read.test(), q, Ls3(Nt.Wd.arr{a, s0, k0}, nn, ii, a, A.Sh.wd(t, b), top), s, fs, r), Ace.Got(t, ea, j, s, r)))) -> Read.of(q, [Nt.Wd.arr{a, s0, k0}, nn, ii], s, fs, t, ea, j):
  (+r, (d, got)) = g
  (r, (head.does(s, q, a, s0, k0, nn, ii, t, b, top, f, fs, r, hf, fa, fb, ia, ib, ha, hb, d), got))

def blk.at(+q: Nat, +a: Nat, +s0: Nat, +k0: Nat, +nn: Nt.Wd, +ii: Nt.Wd, +i: Nat, +ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, +u: A.Sh, +kb: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +ea: List<&2, A.Row()>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ni: Num.is(ii, i), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))), +mm: Al.Memory(ds, Nt.State.flat(s)),
  +ist: Al.Block.is(A.Blk{t, kb, es, us}, b, Nt.Flat.ws(Nt.State.flat(s)), A.Flat.end(Nt.State.flat(s))), +at: {A.Vers.at(us, es, 2n+b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}, +lt: Sp.Le(1n+Nat.add(i, s0), A.Els.len(ea)), word: Ag.Word.at(ds, Nt.Flat.ws(Nt.State.flat(s)), a, A.Sh.wd(t, b)), slow: Slow(q, a, s0, k0, i, s, fs, t, ea), bl: Ast.Block.of(Nt.State.flat(s), ds, u, b, kb, es, us, a, ea)) -> Read.of(q, [Nt.Wd.arr{a, s0, k0}, nn, ii], s, fs, t, ea, Nat.add(i, s0)):
  (+ha, held0) = word
  (_, (_, (_, (_, (+top, (_, (+hi, fu0))))))) = bl
  +fu = {fu0 : {Nt.Nat.fits(A.Olds.top(us, 2n+b)) == True{} : Bool}}
  +held = {held0 : Al.Held(ds, a, 1n)}
  +f = Nt.State.flat(s)
  +end = A.Flat.end(f)
  +ina = {Al.held.in(ds, f, a, 1n, 1n+a, mm, held, K.le.refl(1n+a)) : Sp.Le(1n+a, end)}
  got.head(q, a, s0, k0, nn, ii, t, b, A.Olds.top(us, 2n+b), Nat.add(i, s0), ea, s, f, fs, {==}, Ft.below(a, end, c, K.le.trans(a, 1n+a, end, L.le.up(1n, a), ina)), Ft.below(b, end, c, K.le.trans(b, 3n+b, end, L.le.up(3n, b), hi)), ina, K.le.trans(1n+b, 3n+b, end, L.le.up(2n, 1n+b), hi), ha, top,
    ver.goes(q, a, s0, k0, nn, ii, i, t, b, kb, es, us, ea, s, f, fs, {==}, ni, c, ist, at, lt, fu, slow, Ae.known(Nat.is_eq(A.Olds.top(us, 2n+b), a))))

def blk.goes(+q: Nat, +a: Nat, +s0: Nat, +k0: Nat, +nn: Nt.Wd, +ii: Nt.Wd, +i: Nat, +ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, x: A.Blk, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ni: Num.is(ii, i), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))), +flat: A.Flat.is(Nt.State.flat(s), ds, max),
  +has: A.Dir.has(ds, b, x), +sh: {A.Blk.sh(x) == t : A.Sh}, +at: {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}, +lt: Sp.Le(1n+Nat.add(i, s0), A.Els.len(ea)), +word: Ag.Word.at(ds, Nt.Flat.ws(Nt.State.flat(s)), a, A.Sh.wd(t, b)), slow: Slow(q, a, s0, k0, i, s, fs, t, ea)) -> Read.of(q, [Nt.Wd.arr{a, s0, k0}, nn, ii], s, fs, t, ea, Nat.add(i, s0)):
  match x:
    case A.Blk{+u, +kb, +es, +us}:
      +f = Nt.State.flat(s)
      +end = A.Flat.end(f)
      +e = {Equal.sym(A.Sh, u, t, sh) : {t == u : A.Sh}}
      +rd = {Ag.flat.reads(ds, f, max, c, flat) : Ag.Reads(ds, f)}
      +mm = {Ag.reads.memory(ds, f, rd) : Al.Memory(ds, f)}
      +is0 = {Ag.dir.is(ds, f, max, b, A.Blk{u, kb, es, us}, flat, has) : Al.Block.is(A.Blk{u, kb, es, us}, b, Nt.Flat.ws(f), end)}
      +ist = {(%sh : Al.Block.is(A.Blk{_, kb, es, us}, b, Nt.Flat.ws(f), end); is0) : Al.Block.is(A.Blk{t, kb, es, us}, b, Nt.Flat.ws(f), end)}
      blk.at(q, a, s0, k0, nn, ii, i, ds, t, b, u, kb, es, us, ea, s, fs, ni, c, mm, ist, at, lt, word, slow, Ast.block.of(f, ds, u, b, kb, es, us, a, ea, has, at, rd, is0))
    case A.Gap{+n}:
      K.none.some(List<&2, A.Row()>, Read.of(q, [Nt.Wd.arr{a, s0, k0}, nn, ii], s, fs, t, ea, Nat.add(i, s0)), ea, at)
    case A.Log{+n, +vs}:
      K.none.some(List<&2, A.Row()>, Read.of(q, [Nt.Wd.arr{a, s0, k0}, nn, ii], s, fs, t, ea, Nat.add(i, s0)), ea, at)

# LAW: the code gives the element i of a flat array, as Rt.array.get does
def read.run(+q: Nat, +a: Nat, +s0: Nat, +k0: Nat, +nn: Nt.Wd, +ii: Nt.Wd, +i: Nat, +ds: List<&2, A.Blk>, +t: A.Sh, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Ace.Get.found(fs), +ni: Num.is(ii, i), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))), +flat: A.Flat.is(Nt.State.flat(s), ds, max),
  +sees: A.Dir.sees(ds, a, t, ea), +lt: Sp.Le(1n+Nat.add(i, s0), A.Els.len(ea)), room: Ace.Roomy(s), +steps: Sp.Le(10n+A.Flat.end(Nt.State.flat(s)), q)) -> Read.of(q, [Nt.Wd.arr{a, s0, k0}, nn, ii], s, fs, t, ea, Nat.add(i, s0)):
  (+b, (+x, (+has, (+sh, +at)))) = sees
  +slow = {Ace.get.run(q, a, s0, k0, i, ds, t, ea, max, s, fs, found, c, flat, sees, lt, room, steps) : Slow(q, a, s0, k0, i, s, fs, t, ea)}
  +f = Nt.State.flat(s)
  +ws = Nt.Flat.ws(f)
  +rd = {Ag.flat.reads(ds, f, max, c, flat) : Ag.Reads(ds, f)}
  +in = {Al.memory.in(ds, f, Ag.reads.memory(ds, f, rd)) : A.Dir.in(ds, ws)}
  blk.goes(q, a, s0, k0, nn, ii, i, ds, t, b, x, ea, max, s, fs, ni, c, flat, has, sh, at, lt, Ag.blk.word(x, ds, ws, in, a, t, b, ea, Ag.reads.linked(ds, f, b, x, rd, has), has, Al.dir.block(ds, ws, b, x, in, has), sh, at), slow)
