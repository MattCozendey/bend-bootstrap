# arrays: Rt.array.find, the place of an element of a version
# ===========================================================

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_does.bend as D
import ./gc_held.bend as Hd
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./arr_spec.bend as A
import ./arr_mem.bend as Am
import ./arr_els.bend as Ae
import ./arr_ops.bend as Ao
import ./arr_look.bend as Al
import ./arr_push.bend as Au

# A block of a directory
# ----------------------

def Block.is(+x: A.Blk, +b: Nat, +ws: List<&2, Nt.Wd>, +end: Nat) -> Data:
  Sp.And(Sp.And(A.Blk.fine(x, b), A.Blk.in(x, ws, b)), Sp.And(Sp.Le(8n, b), Sp.Le(Nat.add(A.Blk.size(x), b), end)))

def block.up(+x: A.Blk, +b: Nat, +ws: List<&2, Nt.Wd>, +end: Nat, +more: Nat, +le: Sp.Le(end, more), h: Block.is(x, b, ws, end)) -> Block.is(x, b, ws, more):
  (i, (low, hi)) = h
  (i, (low, K.le.trans(Nat.add(A.Blk.size(x), b), end, more, hi, le)))

def dir.block(ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +b: Nat, +x: A.Blk, in: A.Dir.in(ds, ws), has: A.Dir.has(ds, b, x)) -> Block.is(x, b, ws, A.Dir.end(ds)):
  match ds in has:
    case Nil{} _ h:
      Empty.absurd(Block.is(x, b, ws, 8n), h)
    case Con{+y, +rest} Tuple{h, _} Inl{Tuple{e, g}}:
      %e : Block.is(x, _, ws, Nat.add(A.Blk.size(y), A.Dir.end(rest)))
      %g : Block.is(_, A.Dir.end(rest), ws, Nat.add(A.Blk.size(y), A.Dir.end(rest)))
      (h, (Am.end.low(rest), K.le.refl(Nat.add(A.Blk.size(y), A.Dir.end(rest)))))
    case Con{+y, +rest} Tuple{_, more} Inr{h}:
      block.up(x, b, ws, A.Dir.end(rest), Nat.add(A.Blk.size(y), A.Dir.end(rest)), L.le.up(A.Blk.size(y), A.Dir.end(rest)), dir.block(rest, ws, b, x, more, h))

# the version a of a block is one of its words
def olds.at.go(+t: A.Sh, u: A.Old, +rest: List<&2, A.Old>, +es: List<&2, A.El>, +p: Nat, +b: Nat, +a: Nat, +ea: List<&2, A.El>, +ws: List<&2, Nt.Wd>, in: A.Olds.in(t, Con{u, rest}, ws, b, p), n: Ae.Vers.next(A.Sh.r(t), u, rest, es, p, a, ea),
  ih: A.Olds.in(t, rest, ws, b, p) -> {A.Vers.at(A.Sh.r(t), rest, A.Els.undo(es, u), p, a) == Some{ea} : Maybe<&2, List<&2, A.El>>} -> A.Is(ws, a, A.Sh.wd(t, b))) -> A.Is(ws, a, A.Sh.wd(t, b)):
  match u in n:
    case A.Old{_, _, _} Tuple{h, _} Inl{Tuple{e, _}}:
      %e : A.Is(ws, _, A.Sh.wd(t, b))
      h
    case A.Old{_, _, _} Tuple{_, Tuple{_, Tuple{_, more}}} Inr{h}:
      ih(more, h)

def olds.at(+t: A.Sh, us: List<&2, A.Old>, +es: List<&2, A.El>, +p: Nat, +b: Nat, +a: Nat, +ea: List<&2, A.El>, +ws: List<&2, Nt.Wd>, in: A.Olds.in(t, us, ws, b, p), +at: {A.Vers.at(A.Sh.r(t), us, es, p, a) == Some{ea} : Maybe<&2, List<&2, A.El>>}) -> A.Is(ws, a, A.Sh.wd(t, b)):
  match us in:
    case Nil{} h:
      +e = L.fst({p == a : Nat}, {es == ea : List<&2, A.El>}, Ae.vers.first(A.Sh.r(t), p, a, es, ea, at, Ae.known(Nat.is_eq(p, a))))
      %e : A.Is(ws, _, A.Sh.wd(t, b))
      h
    case Con{+u, +rest} h:
      +r = A.Sh.r(t)
      olds.at.go(t, u, rest, es, p, b, a, ea, ws, h, Ae.vers.next(r, u, rest, es, p, a, ea, at, Ae.known(Nat.is_eq(2n+Nat.add(r, A.Olds.top(r, rest, p)), a))), i => g => olds.at(t, rest, A.Els.undo(es, u), p, b, a, ea, ws, i, g))

# Numbers
# -------

# the element j of the block at b. The element n is the first version
def Place(+r: Nat, +j: Nat, +b: Nat) -> Nat:
  A.Block.first(r, j, b)

# the address of an element: Rt.Block.at
def place.exp(+eb: Maybe<&2, Nt.Wd>, +er: Maybe<&2, Nt.Wd>, +ej: Maybe<&2, Nt.Wd>, +r: Nat, +b: Nat, +j: Nat, hb: {eb == Some{Nt.Wd.adr{b}} : Maybe<&2, Nt.Wd>}, hr: {er == Some{Nt.Wd.num{r}} : Maybe<&2, Nt.Wd>}, hj: {ej == Some{Nt.Wd.num{j}} : Maybe<&2, Nt.Wd>},
  +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +in: Sp.Le(Nat.add(r, Place(r, j, b)), end)) ->
  {Nt.Exp.op.run(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, eb, Some{Nt.Wd.num{2n}}), Nt.Exp.op.run(Nt.Op.mul{}, Nt.Exp.op.run(Nt.Op.add{}, er, Some{Nt.Wd.num{1n}}), ej)) == Some{Nt.Wd.adr{Place(r, j, b)}} : Maybe<&2, Nt.Wd>}:
  +x = Nat.mul(j, 1n+r)
  Ao.op.at(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, eb, Some{Nt.Wd.num{2n}}), Nt.Exp.op.run(Nt.Op.mul{}, Nt.Exp.op.run(Nt.Op.add{}, er, Some{Nt.Wd.num{1n}}), ej), Nt.Wd.adr{2n+b}, Nt.Wd.num{x}, Some{Nt.Wd.adr{Place(r, j, b)}},
    Ao.op.at(Nt.Op.plus{}, eb, Some{Nt.Wd.num{2n}}, Nt.Wd.adr{b}, Nt.Wd.num{2n}, Some{Nt.Wd.adr{2n+b}}, hb, {==}, Ao.plus(b, 2n, 2n+b, {==}, Ft.below(2n+b, end, c, L.lin([b, end, r, x], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.V{2n}, L.P{L.V{3n}, L.P{L.C{2n}, L.V{0n}}}}, L.V{1n}}], (in, Unit{}), {==})))),
    Ao.op.at(Nt.Op.mul{}, Nt.Exp.op.run(Nt.Op.add{}, er, Some{Nt.Wd.num{1n}}), ej, Nt.Wd.num{1n+r}, Nt.Wd.num{j}, Some{Nt.Wd.num{x}},
      Ao.op.at(Nt.Op.add{}, er, Some{Nt.Wd.num{1n}}, Nt.Wd.num{r}, Nt.Wd.num{1n}, Some{Nt.Wd.num{1n+r}}, hr, {==}, Ao.add(r, 1n, 1n+r, {==}, Ft.below(1n+r, end, c, L.lin([b, end, r, x], L.P{L.C{1n}, L.V{2n}}, L.V{1n}, [L.F{L.P{L.V{2n}, L.P{L.V{3n}, L.P{L.C{2n}, L.V{0n}}}}, L.V{1n}}], (in, Unit{}), {==})))),
      hj, Ao.mul(1n+r, j, Ft.below(x, end, c, L.lin([b, end, r, x], L.V{3n}, L.V{1n}, [L.F{L.P{L.V{2n}, L.P{L.V{3n}, L.P{L.C{2n}, L.V{0n}}}}, L.V{1n}}], (in, Unit{}), {==})))),
    Ao.plus(2n+b, x, Place(r, j, b), {==}, Ft.below(Place(r, j, b), end, c, L.lin([b, end, r, x], L.P{L.V{3n}, L.P{L.C{2n}, L.V{0n}}}, L.V{1n}, [L.F{L.P{L.V{2n}, L.P{L.V{3n}, L.P{L.C{2n}, L.V{0n}}}}, L.V{1n}}], (in, Unit{}), {==}))))

# what the shape t of the block at b gives
def sh.adr(t: A.Sh, +b: Nat, h: {Nt.Nat.fits(b) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.adr{}, A.Sh.wd(t, b), Hd.any()) == Some{Nt.Wd.adr{b}} : Maybe<&2, Nt.Wd>}:
  match t:
    case A.Sh{_, _, _}:
      O.fit.yes(Nt.Wd.adr{b}, Nt.Nat.fits(b), h)

def sh.size(t: A.Sh, +b: Nat, h: {Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.size{}, Hd.any(), A.Sh.wd(t, b)) == Some{Nt.Wd.num{A.Sh.r(t)}} : Maybe<&2, Nt.Wd>}:
  match t:
    case A.Sh{_, +r, _}:
      O.fit.yes(Nt.Wd.num{r}, Nt.Nat.fits(r), h)

# Rt.array.find
# -------------

def Find.run(+k: Nat, +a: Nat, +t: A.Sh, +b: Nat, +j: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.array.find()}, [Nt.Wd.adr{a}, A.Sh.wd(t, b), Nt.Wd.num{j}], s, fs)

def Find.found(+fs: List<&2, Nt.Fun>) -> Data:
  Sp.And({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.find()}) == Some{Rt.Fun.array.find()} : Maybe<&2, Nt.Fun>}, Al.Old.found(fs))

def row.hi(+lo: Nat, +lim: Nat, +r: Nat, +v: List<&2, Nt.Wd>, +f: Nt.Wd, +z: Nat, h: Al.Row.at(lo, lim, r, v, f, z)) -> Sp.Le(Nat.add(r, z), lim):
  (_, (_, hi)) = h
  hi

def find.go(+lo: Nat, +lim: Nat, +q: Nat, +a: Nat, +t: A.Sh, +b: Nat, +j: Nat, +w: List<&2, Nt.Wd>, +m: Nat, +v: List<&2, Nt.Wd>, +mm: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.find()}) == Some{Rt.Fun.array.find()} : Maybe<&2, Nt.Fun>}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(Nt.State{mm, gs, pages, max, oks}))), +up: Sp.Le(lim, A.Flat.end(Nt.State.flat(Nt.State{mm, gs, pages, max, oks}))), +inm: Sp.Le(m, A.Flat.end(Nt.State.flat(Nt.State{mm, gs, pages, max, oks}))),
  +ism: A.Is(Nt.Flat.ws(Nt.State.flat(Nt.State{mm, gs, pages, max, oks})), Place(A.Sh.r(t), j, b), Nt.Wd.num{m}), +at: Al.Row.at(lo, lim, A.Sh.r(t), w, Nt.State.flat(Nt.State{mm, gs, pages, max, oks}), 1n+Place(A.Sh.r(t), j, b)),
  +seen: Al.Seen(lo, lim, A.Sh.r(t), q, a, m, w, v, Nt.State{mm, gs, pages, max, oks}, fs)) -> Al.Gives(lo, lim, A.Sh.r(t), v, Nt.State.flat(Nt.State{mm, gs, pages, max, oks}), Nt.State{mm, gs, pages, max, oks}, Find.run(1n+q, a, t, b, j, Nt.State{mm, gs, pages, max, oks}, fs)):
  match seen:
    case Inl{Tuple{lt, Tuple{+z, Tuple{av, run}}}}:
      +s1 = {Nt.State{mm, gs, pages, max, oks} : Nt.State}
      +f = Nt.State.flat(s1)
      +r = A.Sh.r(t)
      +end = A.Flat.end(f)
      +x = Place(r, j, b)
      +tw = A.Sh.wd(t, b)
      +xx = Nat.mul(j, 1n+r)
      +hi = {K.le.trans(Nat.add(r, 1n+x), lim, end, row.hi(lo, lim, r, w, f, 1n+x, at), up) : Sp.Le(Nat.add(r, 1n+x), end)}
      +in = {L.lin([x, end, r], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.V{2n}, L.P{L.C{1n}, L.V{0n}}}, L.V{1n}}], (hi, Unit{}), {==}) : Ao.In(f, x)}
      +rs = {Nt.Res.ret{Nt.Wd.adr{z}, s1} : Nt.Res}
      (z, (av, D.fun.run(Rt.Fun.array.find(), q, [Nt.Wd.adr{a}, tw, Nt.Wd.num{j}], s1, fs, rs, found, {==},
        (Nt.Wd.adr{x}, (place.exp(Nt.Op.run(Nt.Op.adr{}, tw, Hd.any()), Nt.Op.run(Nt.Op.size{}, Hd.any(), tw), Some{Nt.Wd.num{j}}, r, b, j, sh.adr(t, b, Ft.below(b, end, c, L.lin([b, end, r, xx], L.V{0n}, L.V{1n}, [L.F{L.P{L.V{2n}, L.P{L.C{1n}, L.P{L.V{3n}, L.P{L.C{2n}, L.V{0n}}}}}, L.V{1n}}], (hi, Unit{}), {==}))),
            sh.size(t, b, Ft.below(r, end, c, L.lin([x, end, r], L.V{2n}, L.V{1n}, [L.F{L.P{L.V{2n}, L.P{L.C{1n}, L.V{0n}}}, L.V{1n}}], (hi, Unit{}), {==}))), {==}, end, c, L.lin([x, end, r], L.P{L.V{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.V{2n}, L.P{L.C{1n}, L.V{0n}}}, L.V{1n}}], (hi, Unit{}), {==})),
          (Nt.Wd.num{m}, (Ao.fetch(s1, f, Some{Nt.Wd.adr{x}}, x, Nt.Wd.num{m}, {==}, {==}, in, ism),
            Inl{(Al.before(a, m, True{}, f, c, inm, O.lt.yes(a, m, lt)), ([Nt.Wd.adr{a}, Nt.Wd.num{m}], ({==}, run)))})))))))
    case Inr{Tuple{le, +e}}:
      +s1 = {Nt.State{mm, gs, pages, max, oks} : Nt.State}
      +f = Nt.State.flat(s1)
      +r = A.Sh.r(t)
      +end = A.Flat.end(f)
      +x = Place(r, j, b)
      +tw = A.Sh.wd(t, b)
      +xx = Nat.mul(j, 1n+r)
      +hi = {K.le.trans(Nat.add(r, 1n+x), lim, end, row.hi(lo, lim, r, w, f, 1n+x, at), up) : Sp.Le(Nat.add(r, 1n+x), end)}
      +in = {L.lin([x, end, r], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.V{2n}, L.P{L.C{1n}, L.V{0n}}}, L.V{1n}}], (hi, Unit{}), {==}) : Ao.In(f, x)}
      +rs = {Nt.Res.ret{Nt.Wd.adr{1n+x}, s1} : Nt.Res}
      (1n+x, ((%e : Al.Row.at(lo, lim, r, _, f, 1n+x); at), D.fun.run(Rt.Fun.array.find(), q, [Nt.Wd.adr{a}, tw, Nt.Wd.num{j}], s1, fs, rs, found, {==},
        (Nt.Wd.adr{x}, (place.exp(Nt.Op.run(Nt.Op.adr{}, tw, Hd.any()), Nt.Op.run(Nt.Op.size{}, Hd.any(), tw), Some{Nt.Wd.num{j}}, r, b, j, sh.adr(t, b, Ft.below(b, end, c, L.lin([b, end, r, xx], L.V{0n}, L.V{1n}, [L.F{L.P{L.V{2n}, L.P{L.C{1n}, L.P{L.V{3n}, L.P{L.C{2n}, L.V{0n}}}}}, L.V{1n}}], (hi, Unit{}), {==}))),
            sh.size(t, b, Ft.below(r, end, c, L.lin([x, end, r], L.V{2n}, L.V{1n}, [L.F{L.P{L.V{2n}, L.P{L.C{1n}, L.V{0n}}}, L.V{1n}}], (hi, Unit{}), {==}))), {==}, end, c, L.lin([x, end, r], L.P{L.V{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.V{2n}, L.P{L.C{1n}, L.V{0n}}}, L.V{1n}}], (hi, Unit{}), {==})),
          (Nt.Wd.num{m}, (Ao.fetch(s1, f, Some{Nt.Wd.adr{x}}, x, Nt.Wd.num{m}, {==}, {==}, in, ism),
            Inr{(Al.before(a, m, False{}, f, c, inm, O.lt.no(a, m, le)), (Nt.Wd.adr{1n+x}, (Ao.plus(x, 1n, 1n+x, {==}, Ft.below(1n+x, end, c, in)), {==})))})))))))

def find.step(+lo: Nat, +lim: Nat, +q: Nat, +a: Nat, +t: A.Sh, +b: Nat, +j: Nat, +w: List<&2, Nt.Wd>, +m: Nat, +v: List<&2, Nt.Wd>, s: Nt.State, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.find()}) == Some{Rt.Fun.array.find()} : Maybe<&2, Nt.Fun>},
  +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))), +up: Sp.Le(lim, A.Flat.end(Nt.State.flat(s))), +inm: Sp.Le(m, A.Flat.end(Nt.State.flat(s))), +ism: A.Is(Nt.Flat.ws(Nt.State.flat(s)), Place(A.Sh.r(t), j, b), Nt.Wd.num{m}), +at: Al.Row.at(lo, lim, A.Sh.r(t), w, Nt.State.flat(s), 1n+Place(A.Sh.r(t), j, b)),
  +seen: Al.Seen(lo, lim, A.Sh.r(t), q, a, m, w, v, s, fs)) -> Al.Gives(lo, lim, A.Sh.r(t), v, Nt.State.flat(s), s, Find.run(1n+q, a, t, b, j, s, fs)):
  match s seen:
    case Nt.State{+mm, +gs, +pages, +max, +oks} +n:
      find.go(lo, lim, q, a, t, b, j, w, m, v, mm, gs, pages, max, oks, fs, found, c, up, inm, ism, at, n)

# the element j of the version a, which is in the block at b: how a run finds it
def Finds(+lo: Nat, +lim: Nat, +t: A.Sh, +b: Nat, +ea: List<&2, A.El>, +j: Nat, +s: Nt.State, +u: Nt.Res) -> Data:
  Hp.Ex(List<&2, Nt.Wd>, v => Hp.Ex(Nat, m => Sp.And({A.Els.get(ea, j) == Some{A.El{v, m}} : Maybe<&2, A.El>}, Al.Gives(lo, lim, A.Sh.r(t), v, Nt.State.flat(s), s, u))))

def finds.of(+lo: Nat, +lim: Nat, +q: Nat, +a: Nat, +t: A.Sh, +b: Nat, +j: Nat, +w: List<&2, Nt.Wd>, +m: Nat, +ea: List<&2, A.El>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Find.found(fs), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))), +up: Sp.Le(lim, A.Flat.end(Nt.State.flat(s))),
  +inm: Sp.Le(m, A.Flat.end(Nt.State.flat(s))), +place: Sp.And(A.Is(Nt.Flat.ws(Nt.State.flat(s)), Place(A.Sh.r(t), j, b), Nt.Wd.num{m}), A.Row.in(w, Nt.Flat.ws(Nt.State.flat(s)), 1n+Place(A.Sh.r(t), j, b))),
  +from: Sp.Le(lo, 1n+Place(A.Sh.r(t), j, b)), +hi: Sp.Le(Nat.add(A.Sh.r(t), 1n+Place(A.Sh.r(t), j, b)), lim), h: Al.Found(lo, lim, A.Sh.r(t), ea, j, q, a, m, w, s, fs)) -> Finds(lo, lim, t, b, ea, j, s, Find.run(1n+q, a, t, b, j, s, fs)):
  (ism, row) = place
  (+v, (+n, (g, seen))) = h
  (v, (n, (g, find.step(lo, lim, q, a, t, b, j, w, m, v, s, fs, L.fst({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.find()}) == Some{Rt.Fun.array.find()} : Maybe<&2, Nt.Fun>}, Al.Old.found(fs), found), c, up, inm, ism, (row, (from, hi)), seen))))

# there are fewer versions than words
def len.top(+r: Nat, us: List<&2, A.Old>, +p: Nat) -> Sp.Le(Nat.add(A.Olds.len(us), p), A.Olds.top(r, us, p)):
  match us:
    case Nil{}:
      K.le.refl(p)
    case Con{_, +rest}:
      L.lin([A.Olds.len(rest), p, A.Olds.top(r, rest, p), r], L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.P{L.C{2n}, L.P{L.V{3n}, L.V{2n}}}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}], (len.top(r, rest, p), Unit{}), {==})

def steps.old(+r: Nat, +us: List<&2, A.Old>, +p: Nat, +end: Nat, +q: Nat, +t3: Sp.Le(2n+Nat.add(r, A.Olds.top(r, us, p)), end), +steps: Sp.Le(end, q)) -> Sp.Le(1n+A.Olds.len(us), q):
  L.lin([A.Olds.len(us), q, end, A.Olds.top(r, us, p), r, p], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.V{2n}, L.V{1n}}, L.F{L.P{L.C{2n}, L.P{L.V{4n}, L.V{3n}}}, L.V{2n}}, L.F{L.P{L.V{0n}, L.V{5n}}, L.V{3n}}], (steps, (t3, (len.top(r, us, p), Unit{}))), {==})

def find.el(+lim: Nat, +q: Nat, +a: Nat, +t: A.Sh, +j: Nat, +b: Nat, +kb: Nat, +es: List<&2, A.El>, +us: List<&2, A.Old>, +ea: List<&2, A.El>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Find.found(fs), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))), +up: Sp.Le(lim, A.Flat.end(Nt.State.flat(s))),
  +len: {A.Els.len(es) == Nt.Flat.size(kb) : Nat}, +few: Sp.Le(A.Olds.len(us), Nt.Flat.size(kb)), +marks: A.Marks(A.Sh.r(t), us, es, A.Block.first(A.Sh.r(t), Nt.Flat.size(kb), b)), +els: A.Els.in(A.Sh.r(t), es, Nt.Flat.ws(Nt.State.flat(s)), 2n+b),
  +olds: A.Olds.in(t, us, Nt.Flat.ws(Nt.State.flat(s)), b, A.Block.first(A.Sh.r(t), Nt.Flat.size(kb), b)), +hi: Sp.Le(Nat.add(A.Block.size(A.Sh.r(t), Nt.Flat.size(kb)), b), lim),
  +at: {A.Vers.at(A.Sh.r(t), us, es, A.Block.first(A.Sh.r(t), Nt.Flat.size(kb), b), a) == Some{ea} : Maybe<&2, List<&2, A.El>>}, +steps: Sp.Le(A.Flat.end(Nt.State.flat(s)), q), +x: Hp.Ex(A.El, e => {A.Els.get(es, j) == Some{e} : Maybe<&2, A.El>})) ->
  Finds(b, lim, t, b, ea, j, s, Find.run(1n+q, a, t, b, j, s, fs)):
  match x:
    case Tuple{A.El{+w, +m}, +get}:
      +r = A.Sh.r(t)
      +n = Nt.Flat.size(kb)
      +p = A.Block.first(r, n, b)
      +end = lim
      +top = A.Olds.top(r, us, p)
      +t3 = {K.le.trans(2n+Nat.add(r, top), Nat.add(A.Block.size(r, n), b), end, Am.olds.end(r, us, n, b, few), hi) : Sp.Le(2n+Nat.add(r, top), end)}
      +u = Nat.mul(A.Olds.len(us), 2n+r)
      +jn = {(%len : Sp.Le(1n+j, _); Ae.get.lt(es, j, A.El{w, m}, get)) : Sp.Le(1n+j, n)}
      +pe = {Au.place.end(r, j, n, b, jn) : Sp.Le(1n+Nat.add(r, Place(r, j, b)), p)}
      finds.of(b, lim, q, a, t, b, j, w, m, ea, s, fs, found, c, up, K.le.trans(m, end, A.Flat.end(Nt.State.flat(s)), L.lin([m, end, top, r], L.V{0n}, L.V{1n}, [L.F{L.V{0n}, L.V{2n}}, L.F{L.P{L.C{2n}, L.P{L.V{3n}, L.V{2n}}}, L.V{1n}}], (Al.mark.le(r, us, es, p, j, w, m, marks, get), (t3, Unit{})), {==}), up),
        Ae.els.at(r, es, Nt.Flat.ws(Nt.State.flat(s)), 2n+b, j, w, m, els, get),
        L.lin([b, Nat.mul(j, 1n+r)], L.V{0n}, L.P{L.C{1n}, L.P{L.V{1n}, L.P{L.C{2n}, L.V{0n}}}}, [], Unit{}, {==}),
        L.lin([Place(r, j, b), end, top, r, p], L.P{L.V{3n}, L.P{L.C{1n}, L.V{0n}}}, L.V{1n}, [L.F{L.P{L.C{1n}, L.P{L.V{3n}, L.V{0n}}}, L.V{4n}}, L.F{L.V{4n}, L.V{2n}}, L.F{L.P{L.C{2n}, L.P{L.V{3n}, L.V{2n}}}, L.V{1n}}], (pe, (Am.top.le(r, us, p), (t3, Unit{}))), {==}),
        Al.look(b, lim, t, us, es, p, b, a, ea, j, w, m, q, s, fs, L.snd({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.find()}) == Some{Rt.Fun.array.find()} : Maybe<&2, Nt.Fun>}, Al.Old.found(fs), found), c, up, L.lin([b, Nat.mul(n, 1n+r)], L.V{0n}, L.P{L.V{1n}, L.P{L.C{2n}, L.V{0n}}}, [], Unit{}, {==}), t3,
          steps.old(r, us, p, end, q, t3, K.le.trans(end, A.Flat.end(Nt.State.flat(s)), q, up, steps)), marks, olds, at, get))

# LAW: a run finds the element j of a version, and changes nothing
def find.run(k: Nat, +lim: Nat, +a: Nat, +t: A.Sh, +j: Nat, +b: Nat, x: A.Blk, +ea: List<&2, A.El>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Find.found(fs), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))), +up: Sp.Le(lim, A.Flat.end(Nt.State.flat(s))), +steps: Sp.Le(1n+A.Flat.end(Nt.State.flat(s)), k),
  h: Block.is(x, b, Nt.Flat.ws(Nt.State.flat(s)), lim), sh: {A.Blk.sh(x) == t : A.Sh}, +at: {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.El>>}, +lt: Sp.Le(1n+j, A.Els.len(ea))) -> Finds(b, lim, t, b, ea, j, s, Find.run(k, a, t, b, j, s, fs)):
  match k x h:
    case 0n _ _:
      K.ff(Finds(b, lim, t, b, ea, j, s, Find.run(0n, a, t, b, j, s, fs)), steps)
    case 1n+(+q) A.Blk{+u, +kb, +es, +us} Tuple{Tuple{Tuple{Tuple{_, Tuple{_, Tuple{+len, few}}}, Tuple{marks, _}}, Tuple{_, Tuple{_, Tuple{els, olds}}}}, Tuple{_, hi}}:
      %sh : Finds(b, lim, _, b, ea, j, s, Find.run(1n+q, a, _, b, j, s, fs))
      find.el(lim, q, a, u, j, b, kb, es, us, ea, s, fs, found, c, up, len, few, marks, els, olds, hi, at, steps, Ae.get.some(es, j, (%Ae.vers.len(A.Sh.r(u), us, es, A.Block.first(A.Sh.r(u), Nt.Flat.size(kb), b), a, ea, at) : Sp.Le(1n+j, _); lt)))
    case 1n+(+q) A.Gap{_} _:
      K.none.some(List<&2, A.El>, Finds(b, lim, t, b, ea, j, s, Find.run(1n+q, a, t, b, j, s, fs)), ea, at)

# the word of a version
def blk.word(x: A.Blk, +a: Nat, +t: A.Sh, +b: Nat, +ea: List<&2, A.El>, +ws: List<&2, Nt.Wd>, +end: Nat, h: Block.is(x, b, ws, end), sh: {A.Blk.sh(x) == t : A.Sh}, +at: {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.El>>}) -> Sp.And(A.Is(ws, a, A.Sh.wd(t, b)), Sp.Le(2n+Nat.add(A.Sh.r(t), a), end)):
  match x h:
    case A.Blk{+u, +kb, +es, +us} Tuple{Tuple{Tuple{Tuple{_, Tuple{_, Tuple{_, few}}}, _}, Tuple{_, Tuple{_, Tuple{_, olds}}}}, Tuple{_, hi}}:
      +r = A.Sh.r(u)
      +n = Nt.Flat.size(kb)
      +p = A.Block.first(r, n, b)
      +top = A.Olds.top(r, us, p)
      %sh : Sp.And(A.Is(ws, a, A.Sh.wd(_, b)), Sp.Le(2n+Nat.add(A.Sh.r(_), a), end))
      (olds.at(u, us, es, p, b, a, ea, ws, olds, at), L.lin([a, end, top, r], L.P{L.C{2n}, L.P{L.V{3n}, L.V{0n}}}, L.V{1n}, [L.F{L.V{0n}, L.V{2n}}, L.F{L.P{L.C{2n}, L.P{L.V{3n}, L.V{2n}}}, L.V{1n}}],
        (L.snd(Sp.Le(p, a), Sp.Le(a, top), Ae.vers.le(r, us, es, p, a, ea, at)), (K.le.trans(2n+Nat.add(r, top), Nat.add(A.Block.size(r, n), b), end, Am.olds.end(r, us, n, b, few), hi), Unit{})), {==}))
    case A.Gap{_} _:
      K.none.some(List<&2, A.El>, Sp.And(A.Is(ws, a, A.Sh.wd(t, b)), Sp.Le(2n+Nat.add(A.Sh.r(t), a), end)), ea, at)

# LAW: what is needed of a directory to find the elements of a version
def dir.is(+ds: List<&2, A.Blk>, +f: Nt.Wd, +max: Nat, +b: Nat, +x: A.Blk, h: A.Flat.is(f, ds, max), has: A.Dir.has(ds, b, x)) -> Block.is(x, b, Nt.Flat.ws(f), A.Flat.end(f)):
  (in, (_, (_, (le, _)))) = h
  block.up(x, b, Nt.Flat.ws(f), A.Dir.end(ds), A.Flat.end(f), le, dir.block(ds, Nt.Flat.ws(f), b, x, in, has))
