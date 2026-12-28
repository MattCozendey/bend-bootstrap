# arrays: Rt.array.find, the place of an element of a version
# ===========================================================

import Base
import ../../../Shared/proofs/kit.bend as K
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

# Numbers
# -------

# the element j of the block at b
def Place(+r: Nat, +j: Nat, +b: Nat) -> Nat:
  Nat.add(Nat.mul(j, r), 3n+b)

# the address of an element: Rt.Block.at
def place.exp(+eb: Maybe<&2, Nt.Wd>, +er: Maybe<&2, Nt.Wd>, +ej: Maybe<&2, Nt.Wd>, +r: Nat, +b: Nat, +j: Nat, hb: {eb == Some{Nt.Wd.adr{b}} : Maybe<&2, Nt.Wd>}, hr: {er == Some{Nt.Wd.num{r}} : Maybe<&2, Nt.Wd>}, hj: {ej == Some{Nt.Wd.num{j}} : Maybe<&2, Nt.Wd>},
  +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +in: Sp.Le(Place(r, j, b), end)) ->
  {Nt.Exp.op.run(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, eb, Some{Nt.Wd.num{3n}}), Nt.Exp.op.run(Nt.Op.mul{}, er, ej)) == Some{Nt.Wd.adr{Place(r, j, b)}} : Maybe<&2, Nt.Wd>}:
  +x = Nat.mul(j, r)
  Ao.op.at(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, eb, Some{Nt.Wd.num{3n}}), Nt.Exp.op.run(Nt.Op.mul{}, er, ej), Nt.Wd.adr{3n+b}, Nt.Wd.num{x}, Some{Nt.Wd.adr{Place(r, j, b)}},
    Ao.op.at(Nt.Op.plus{}, eb, Some{Nt.Wd.num{3n}}, Nt.Wd.adr{b}, Nt.Wd.num{3n}, Some{Nt.Wd.adr{3n+b}}, hb, {==}, Ao.plus(b, 3n, 3n+b, {==}, Ft.below(3n+b, end, c, L.lin([b, end, x], L.P{L.C{3n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.V{2n}, L.P{L.C{3n}, L.V{0n}}}, L.V{1n}}], (in, Unit{}), {==})))),
    Ao.op.at(Nt.Op.mul{}, er, ej, Nt.Wd.num{r}, Nt.Wd.num{j}, Some{Nt.Wd.num{x}}, hr, hj, Ao.mul(r, j, Ft.below(x, end, c, L.lin([b, end, x], L.V{2n}, L.V{1n}, [L.F{L.P{L.V{2n}, L.P{L.C{3n}, L.V{0n}}}, L.V{1n}}], (in, Unit{}), {==})))),
    Ao.plus(3n+b, x, Place(r, j, b), {==}, Ft.below(Place(r, j, b), end, c, in)))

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

# what a run needs of the memory to find an element
def Reads(+ds: List<&2, A.Blk>, +f: Nt.Wd) -> Data:
  Sp.And(Al.Memory(ds, f), Sp.And(A.Dir.linked(ds, ds), Sp.Le(A.Dir.vers(ds), A.Dir.ents(ds))))

# the element is at x in its block, whose newest version is q: this one is a, or the run goes on from there
def find.go(+k: Nat, +a: Nat, +t: A.Sh, +b: Nat, +j: Nat, +q: Nat, s: Nt.State, +fs: List<&2, Nt.Fun>, +u: Nt.Res, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.find()}) == Some{Rt.Fun.array.find()} : Maybe<&2, Nt.Fun>}, +end: Nat, +ee: {A.Flat.end(Nt.State.flat(s)) == end : Nat}, +c: Ft.Cap(Sp.Pages.most(), end),
  +in: Sp.Le(Place(A.Sh.r(t), j, b), end), +fr: Sp.Le(A.Sh.r(t), end), +fit: {Nt.Nat.fits(q) == True{} : Bool}, +top: A.Is(Nt.Flat.ws(Nt.State.flat(s)), b, Nt.Wd.num{q}),
  h: Sp.Alt(Sp.And({Nat.is_eq(q, a) == True{} : Bool}, {Nt.Res.ret{Nt.Wd.adr{Place(A.Sh.r(t), j, b)}, s} == u : Nt.Res}), Sp.And({Nat.is_eq(q, a) == False{} : Bool}, {Al.Old.run(k, a, q, j, Place(A.Sh.r(t), j, b), s, fs) == u : Nt.Res}))) -> {Find.run(1n+k, a, t, b, j, s, fs) == u : Nt.Res}:
  match s h:
    case Nt.State{+mm, +gs, +pages, +max, +oks} Inl{Tuple{e, g}}:
      +s1 = {Nt.State{mm, gs, pages, max, oks} : Nt.State}
      +f = Nt.State.flat(s1)
      +r = A.Sh.r(t)
      +x = Place(r, j, b)
      +tw = A.Sh.wd(t, b)
      +hb = {sh.adr(t, b, Ft.below(b, end, c, L.lin([b, end, Nat.mul(j, r)], L.V{0n}, L.V{1n}, [L.F{L.P{L.V{2n}, L.P{L.C{3n}, L.V{0n}}}, L.V{1n}}], (in, Unit{}), {==}))) : {Nt.Op.run(Nt.Op.adr{}, tw, Hd.any()) == Some{Nt.Wd.adr{b}} : Maybe<&2, Nt.Wd>}}
      D.fun.run(Rt.Fun.array.find(), k, [Nt.Wd.adr{a}, tw, Nt.Wd.num{j}], s1, fs, u, found, {==},
        (Nt.Wd.adr{x}, (place.exp(Nt.Op.run(Nt.Op.adr{}, tw, Hd.any()), Nt.Op.run(Nt.Op.size{}, Hd.any(), tw), Some{Nt.Wd.num{j}}, r, b, j, hb, sh.size(t, b, Ft.below(r, end, c, fr)), {==}, end, c, in),
          (Nt.Wd.num{q}, (Ao.fetch(s1, f, Nt.Op.run(Nt.Op.adr{}, tw, Hd.any()), b, Nt.Wd.num{q}, {==}, hb, (%Equal.sym(Nat, A.Flat.end(f), end, ee) : Sp.Le(1n+b, _); L.lin([b, end, Nat.mul(j, r)], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.V{2n}, L.P{L.C{3n}, L.V{0n}}}, L.V{1n}}], (in, Unit{}), {==})), top),
            Inl{(Al.is.at(q, a, True{}, fit, e), (Nt.Wd.adr{x}, ({==}, g)))})))))
    case Nt.State{+mm, +gs, +pages, +max, +oks} Inr{Tuple{e, g}}:
      +s1 = {Nt.State{mm, gs, pages, max, oks} : Nt.State}
      +f = Nt.State.flat(s1)
      +r = A.Sh.r(t)
      +x = Place(r, j, b)
      +tw = A.Sh.wd(t, b)
      +hb = {sh.adr(t, b, Ft.below(b, end, c, L.lin([b, end, Nat.mul(j, r)], L.V{0n}, L.V{1n}, [L.F{L.P{L.V{2n}, L.P{L.C{3n}, L.V{0n}}}, L.V{1n}}], (in, Unit{}), {==}))) : {Nt.Op.run(Nt.Op.adr{}, tw, Hd.any()) == Some{Nt.Wd.adr{b}} : Maybe<&2, Nt.Wd>}}
      D.fun.run(Rt.Fun.array.find(), k, [Nt.Wd.adr{a}, tw, Nt.Wd.num{j}], s1, fs, u, found, {==},
        (Nt.Wd.adr{x}, (place.exp(Nt.Op.run(Nt.Op.adr{}, tw, Hd.any()), Nt.Op.run(Nt.Op.size{}, Hd.any(), tw), Some{Nt.Wd.num{j}}, r, b, j, hb, sh.size(t, b, Ft.below(r, end, c, fr)), {==}, end, c, in),
          (Nt.Wd.num{q}, (Ao.fetch(s1, f, Nt.Op.run(Nt.Op.adr{}, tw, Hd.any()), b, Nt.Wd.num{q}, {==}, hb, (%Equal.sym(Nat, A.Flat.end(f), end, ee) : Sp.Le(1n+b, _); L.lin([b, end, Nat.mul(j, r)], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.V{2n}, L.P{L.C{3n}, L.V{0n}}}, L.V{1n}}], (in, Unit{}), {==})), top),
            Inr{(Al.is.at(q, a, False{}, fit, e), ([Nt.Wd.adr{a}, Nt.Wd.num{q}, Nt.Wd.num{j}, Nt.Wd.adr{x}], ({==}, g)))})))))

# there are fewer versions than words
def ents.len(vs: List<&2, A.Ent>, +b: Nat) -> Sp.Le(Nat.add(A.Ents.len(vs), 3n+b), A.Ents.end(vs, b)):
  match vs:
    case Nil{}:
      K.le.refl(3n+b)
    case Con{A.Ent{_, _, _, _, +w}, +rest}:
      L.lin([A.Ents.len(rest), b, A.Ents.end(rest, b), List.length(&2, Nt.Wd, w)], L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.C{3n}, L.V{1n}}}, L.P{L.P{L.C{3n}, L.V{3n}}, L.V{2n}}, [L.F{L.P{L.V{0n}, L.P{L.C{3n}, L.V{1n}}}, L.V{2n}}], (ents.len(rest, b), Unit{}), {==})

def blk.logs(x: A.Blk, +b: Nat, fine: A.Blk.fine(x, b)) -> Sp.Le(A.Blk.logs(x), A.Blk.size(x)):
  match x:
    case A.Blk{+t, +k, _, _}:
      K.le.of_zero(A.Block.size(A.Sh.r(t), Nt.Flat.size(k)))
    case A.Gap{+n}:
      K.le.of_zero(2n+n)
    case A.Log{+n, +vs}:
      L.lin([A.Ents.len(vs), A.Ents.end(vs, b), n, b], L.V{0n}, L.P{L.C{3n}, L.V{2n}}, [L.F{L.P{L.V{0n}, L.P{L.C{3n}, L.V{3n}}}, L.V{1n}}, L.F{L.V{1n}, L.P{L.C{3n}, L.P{L.V{2n}, L.V{3n}}}}], (ents.len(vs, b), (L.fst(Sp.Le(A.Ents.end(vs, b), 3n+Nat.add(n, b)), A.Ents.fine(vs), fine), Unit{})), {==})

def dir.ents(ds: List<&2, A.Blk>, -ws: List<&2, Nt.Wd>, in: A.Dir.in(ds, ws)) -> Sp.Le(Nat.add(A.Dir.ents(ds), 8n), A.Dir.end(ds)):
  match ds in:
    case Nil{} _:
      {==}
    case Con{+x, +rest} Tuple{Tuple{f, _}, more}:
      L.lin([A.Blk.logs(x), A.Dir.ents(rest), A.Blk.size(x), A.Dir.end(rest)], L.P{L.P{L.V{0n}, L.V{1n}}, L.C{8n}}, L.P{L.V{2n}, L.V{3n}}, [L.F{L.V{0n}, L.V{2n}}, L.F{L.P{L.V{1n}, L.C{8n}}, L.V{3n}}], (blk.logs(x, A.Dir.end(rest), f), (dir.ents(rest, ws, more), Unit{})), {==})

def dir.vers(ds: List<&2, A.Blk>, +b: Nat, +x: A.Blk, has: A.Dir.has(ds, b, x)) -> Sp.Le(A.Blk.vers(x), A.Dir.vers(ds)):
  match ds has:
    case Nil{} e:
      Empty.absurd(Sp.Le(A.Blk.vers(x), 0n), e)
    case Con{+y, +rest} Inl{Tuple{_, g}}:
      %g : Sp.Le(A.Blk.vers(_), Nat.add(A.Blk.vers(y), A.Dir.vers(rest)))
      L.lin([A.Blk.vers(y), A.Dir.vers(rest)], L.V{0n}, L.P{L.V{0n}, L.V{1n}}, [], Unit{}, {==})
    case Con{+y, +rest} Inr{h}:
      K.le.trans(A.Blk.vers(x), A.Dir.vers(rest), Nat.add(A.Blk.vers(y), A.Dir.vers(rest)), dir.vers(rest, b, x, h), L.le.up(A.Blk.vers(y), A.Dir.vers(rest)))

def linked.has(xs: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +b: Nat, +x: A.Blk, h: A.Dir.linked(xs, ds), has: A.Dir.has(xs, b, x)) -> A.Blk.linked(x, b, ds):
  match xs h has:
    case Nil{} _ e:
      Empty.absurd(A.Blk.linked(x, b, ds), e)
    case Con{_, +rest} Tuple{l, _} Inl{Tuple{e, g}}:
      %e : A.Blk.linked(x, _, ds)
      %g : A.Blk.linked(_, A.Dir.end(rest), ds)
      l
    case Con{_, +rest} Tuple{_, more} Inr{g}:
      linked.has(rest, ds, b, x, more, g)

# the newest version has the elements es
def vers.top(us: List<&2, A.Old>, +es: List<&2, A.Row()>, +p: Nat, +a: Nat, +ea: List<&2, A.Row()>, e: {Nat.is_eq(A.Olds.top(us, p), a) == True{} : Bool}, h: {A.Vers.at(us, es, p, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}) -> {es == ea : List<&2, A.Row()>}:
  match us:
    case Nil{}:
      Ae.pick.yes(Nat.is_eq(p, a), es, None{}, ea, e, h)
    case Con{+u, +rest}:
      Ae.pick.yes(Nat.is_eq(A.Old.adr(u), a), es, A.Vers.at(rest, A.Els.undo(es, u), p, a), ea, e, h)

# where a block starts
def held.block(+ds: List<&2, A.Blk>, +b: Nat, +t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, has: A.Dir.has(ds, b, A.Blk{t, k, es, us})) -> Al.Held(ds, b, Nat.add(3n, Nat.mul(Nt.Flat.size(k), A.Sh.r(t)))):
  (b, (A.Blk{t, k, es, us}, (has, ({==}, (K.le.refl(b), K.le.refl(Nat.add(A.Block.size(A.Sh.r(t), Nt.Flat.size(k)), b)))))))

# the word of a version
def Word.at(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +a: Nat, +w: Nt.Wd) -> Data:
  Sp.And(A.Is(ws, a, w), Al.Held(ds, a, 1n))

def ent.word(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +p: Nat, +j: Nat, +w: A.Row(), +a: Nat, h: Sp.And(A.Ent.in(A.Ent{t, b, p, j, w}, ws, a), Al.Held(ds, a, 3n+List.length(&2, Nt.Wd, w)))) -> Word.at(ds, ws, a, A.Sh.wd(t, b)):
  ((i, _), held) = h
  (i, Al.held.less(ds, a, 3n+List.length(&2, Nt.Wd, w), a, 1n, K.le.refl(a), L.lin([a, List.length(&2, Nt.Wd, w)], L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{3n}, L.V{1n}}, L.V{0n}}, [], Unit{}, {==}), held))

def vers.word.first(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +p: Nat, +a: Nat, +es: List<&2, A.Row()>, +ea: List<&2, A.Row()>, h: Sp.And({p == a : Nat}, {es == ea : List<&2, A.Row()>}), g: Word.at(ds, ws, p, w)) -> Word.at(ds, ws, a, w):
  (e, _) = h
  %e : Word.at(ds, ws, _, w)
  g

def vers.word.next(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +u: A.Old, +rest: List<&2, A.Old>, +es: List<&2, A.Row()>, +p: Nat, +a: Nat, +ea: List<&2, A.Row()>, n: Ae.Vers.next(u, rest, es, p, a, ea), g: Word.at(ds, ws, A.Old.adr(u), w),
  ih: {A.Vers.at(rest, A.Els.undo(es, u), p, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>} -> Word.at(ds, ws, a, w)) -> Word.at(ds, ws, a, w):
  match n:
    case Inl{Tuple{e, _}}:
      %e : Word.at(ds, ws, _, w)
      g
    case Inr{h}:
      ih(h)

def vers.word(us: List<&2, A.Old>, +ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +in: A.Dir.in(ds, ws), +t: A.Sh, +b: Nat, +es: List<&2, A.Row()>, +a: Nat, +ea: List<&2, A.Row()>, links: A.Olds.linked(t, us, b, ds), +first: Word.at(ds, ws, 2n+b, A.Sh.wd(t, b)), +at: {A.Vers.at(us, es, 2n+b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}) -> Word.at(ds, ws, a, A.Sh.wd(t, b)):
  match us links:
    case Nil{} _:
      vers.word.first(ds, ws, A.Sh.wd(t, b), 2n+b, a, es, ea, Ae.vers.first(2n+b, a, es, ea, at, Ae.known(Nat.is_eq(2n+b, a))), first)
    case Con{A.Old{+x, +i, +v}, +rest} Tuple{lg, +more}:
      +p = A.Olds.top(rest, 2n+b)
      vers.word.next(ds, ws, A.Sh.wd(t, b), A.Old{x, i, v}, rest, es, 2n+b, a, ea, Ae.vers.next(A.Old{x, i, v}, rest, es, 2n+b, a, ea, at, Ae.known(Nat.is_eq(x, a))), ent.word(ds, ws, t, b, p, i, v, x, Al.logs.word(ds, ws, x, A.Ent{t, b, p, i, v}, in, lg)),
        +g => vers.word(rest, ds, ws, in, t, b, A.Els.set(es, i, v), a, ea, more, first, g))

def blk.word(x: A.Blk, +ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +in: A.Dir.in(ds, ws), +a: Nat, +t: A.Sh, +b: Nat, +ea: List<&2, A.Row()>, links: A.Blk.linked(x, b, ds), +has: A.Dir.has(ds, b, x), h: Al.Block.is(x, b, ws, A.Dir.end(ds)), sh: {A.Blk.sh(x) == t : A.Sh}, +at: {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}) -> Word.at(ds, ws, a, A.Sh.wd(t, b)):
  match x links h:
    case A.Blk{+u, +kb, +es, +us} l Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{s, _}}}}, _}:
      +n = Nat.mul(Nt.Flat.size(kb), A.Sh.r(u))
      %sh : Word.at(ds, ws, a, A.Sh.wd(_, b))
      vers.word(us, ds, ws, in, u, b, es, a, ea, l, (s, Al.held.less(ds, b, 3n+n, 2n+b, 1n, L.lin([b], L.V{0n}, L.P{L.C{2n}, L.V{0n}}, [], Unit{}, {==}), L.lin([b, n], L.P{L.C{3n}, L.V{0n}}, L.P{L.P{L.C{3n}, L.V{1n}}, L.V{0n}}, [], Unit{}, {==}), held.block(ds, b, u, kb, es, us, has))), at)
    case A.Gap{_} _ _:
      K.none.some(List<&2, A.Row()>, Word.at(ds, ws, a, A.Sh.wd(t, b)), ea, at)
    case A.Log{_, _} _ _:
      K.none.some(List<&2, A.Row()>, Word.at(ds, ws, a, A.Sh.wd(t, b)), ea, at)

# LAW: what is needed of a directory to find the elements of a version
def flat.reads(+ds: List<&2, A.Blk>, +f: Nt.Wd, +max: Nat, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), h: A.Flat.is(f, ds, max)) -> Reads(ds, f):
  (in, ((_, (_, (_, ((_, (links, few)), _)))), (_, (le, _)))) = h
  ((in, (le, c)), (links, few))

def dir.is(+ds: List<&2, A.Blk>, +f: Nt.Wd, +max: Nat, +b: Nat, +x: A.Blk, h: A.Flat.is(f, ds, max), has: A.Dir.has(ds, b, x)) -> Al.Block.is(x, b, Nt.Flat.ws(f), A.Flat.end(f)):
  (in, (_, (_, (le, _)))) = h
  Al.block.up(x, b, Nt.Flat.ws(f), A.Dir.end(ds), A.Flat.end(f), le, Al.dir.block(ds, Nt.Flat.ws(f), b, x, in, has))

# LAW: a run finds the element j of a version, and changes nothing
def find.old(+k: Nat, +ds: List<&2, A.Blk>, +a: Nat, +t: A.Sh, +j: Nat, +b: Nat, +q: Nat, +ea: List<&2, A.Row()>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.find()}) == Some{Rt.Fun.array.find()} : Maybe<&2, Nt.Fun>}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))),
  +in: Sp.Le(Place(A.Sh.r(t), j, b), A.Flat.end(Nt.State.flat(s))), +fr: Sp.Le(A.Sh.r(t), A.Flat.end(Nt.State.flat(s))), +fit: {Nt.Nat.fits(q) == True{} : Bool}, +top: A.Is(Nt.Flat.ws(Nt.State.flat(s)), b, Nt.Wd.num{q}), +ne: {Nat.is_eq(q, a) == False{} : Bool},
  h: Al.Found(ds, A.Sh.r(t), ea, j, s, Al.Old.run(k, a, q, j, Place(A.Sh.r(t), j, b), s, fs))) -> Al.Found(ds, A.Sh.r(t), ea, j, s, Find.run(1n+k, a, t, b, j, s, fs)):
  Al.found.move(ds, A.Sh.r(t), ea, j, s, Al.Old.run(k, a, q, j, Place(A.Sh.r(t), j, b), s, fs), Find.run(1n+k, a, t, b, j, s, fs), find.go(k, a, t, b, j, q, s, fs, Al.Old.run(k, a, q, j, Place(A.Sh.r(t), j, b), s, fs), found, A.Flat.end(Nt.State.flat(s)), {==}, c, in, fr, fit, top, Inr{(ne, {==})}), h)

def find.case(+k: Nat, +ds: List<&2, A.Blk>, +a: Nat, +t: A.Sh, +j: Nat, +b: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +ea: List<&2, A.Row()>, +w: A.Row(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.find()}) == Some{Rt.Fun.array.find()} : Maybe<&2, Nt.Fun>}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))),
  +in: Sp.Le(Place(A.Sh.r(t), j, b), A.Flat.end(Nt.State.flat(s))), +fr: Sp.Le(A.Sh.r(t), A.Flat.end(Nt.State.flat(s))), +fit: {Nt.Nat.fits(A.Olds.top(us, 2n+b)) == True{} : Bool}, +top: A.Is(Nt.Flat.ws(Nt.State.flat(s)), b, Nt.Wd.num{A.Olds.top(us, 2n+b)}), +at: {A.Vers.at(us, es, 2n+b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>},
  +get: {A.Els.get(es, j) == Some{w} : Maybe<&2, A.Row()>}, here: Al.Row.at(ds, A.Sh.r(t), w, Nt.State.flat(s), Place(A.Sh.r(t), j, b)), h: Al.Found(ds, A.Sh.r(t), ea, j, s, Al.Old.run(k, a, A.Olds.top(us, 2n+b), j, Place(A.Sh.r(t), j, b), s, fs)), e: Ae.Known(Nat.is_eq(A.Olds.top(us, 2n+b), a))) -> Al.Found(ds, A.Sh.r(t), ea, j, s, Find.run(1n+k, a, t, b, j, s, fs)):
  match e:
    case Inl{+g}:
      +x = Place(A.Sh.r(t), j, b)
      Al.found.here(ds, A.Sh.r(t), es, ea, j, w, x, s, Find.run(1n+k, a, t, b, j, s, fs), get, here, vers.top(us, es, 2n+b, a, ea, g, at), find.go(k, a, t, b, j, A.Olds.top(us, 2n+b), s, fs, Nt.Res.ret{Nt.Wd.adr{x}, s}, found, A.Flat.end(Nt.State.flat(s)), {==}, c, in, fr, fit, top, Inl{(g, {==})}))
    case Inr{+g}:
      find.old(k, ds, a, t, j, b, A.Olds.top(us, 2n+b), ea, s, fs, found, c, in, fr, fit, top, g, h)

def at.top(us: List<&2, A.Old>, +es: List<&2, A.Row()>, +p: Nat) -> {A.Vers.at(us, es, p, A.Olds.top(us, p)) == Some{es} : Maybe<&2, List<&2, A.Row()>>}:
  match us:
    case Nil{}:
      %Equal.sym(Bool, Nat.is_eq(p, p), True{}, K.eq.refl(p)) : {A.Pick(_, es, None{}) == Some{es} : Maybe<&2, List<&2, A.Row()>>}
      {==}
    case Con{+u, +rest}:
      %Equal.sym(Bool, Nat.is_eq(A.Old.adr(u), A.Old.adr(u)), True{}, K.eq.refl(A.Old.adr(u))) : {A.Pick(_, es, A.Vers.at(rest, A.Els.undo(es, u), p, A.Old.adr(u))) == Some{es} : Maybe<&2, List<&2, A.Row()>>}
      {==}

def reads.memory(-ds: List<&2, A.Blk>, -f: Nt.Wd, m: Reads(ds, f)) -> Al.Memory(ds, f):
  (h, _) = m
  h

def memory.cap(-ds: List<&2, A.Blk>, -f: Nt.Wd, m: Al.Memory(ds, f)) -> Ft.Cap(Sp.Pages.most(), A.Flat.end(f)):
  (_, (_, c)) = m
  c

def reads.linked(+ds: List<&2, A.Blk>, -f: Nt.Wd, +b: Nat, +x: A.Blk, m: Reads(ds, f), has: A.Dir.has(ds, b, x)) -> A.Blk.linked(x, b, ds):
  (_, (l, _)) = m
  linked.has(ds, ds, b, x, l, has)

# a block has fewer versions than the memory has words
def reads.few(+ds: List<&2, A.Blk>, +f: Nt.Wd, +b: Nat, +x: A.Blk, m: Reads(ds, f), +has: A.Dir.has(ds, b, x)) -> Sp.Le(1n+A.Blk.vers(x), A.Flat.end(f)):
  ((in, (up, _)), (_, few)) = m
  L.lin([A.Blk.vers(x), A.Dir.vers(ds), A.Dir.ents(ds), A.Dir.end(ds), A.Flat.end(f)], L.P{L.C{1n}, L.V{0n}}, L.V{4n}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{1n}, L.V{2n}}, L.F{L.P{L.V{2n}, L.C{8n}}, L.V{3n}}, L.F{L.V{3n}, L.V{4n}}], (dir.vers(ds, b, x, has), (few, (dir.ents(ds, Nt.Flat.ws(f), in), (up, Unit{})))), {==})

# the newest version is in the memory
def top.fits(+ds: List<&2, A.Blk>, +f: Nt.Wd, +a: Nat, +w: Nt.Wd, +m: Al.Memory(ds, f), h: Word.at(ds, Nt.Flat.ws(f), a, w)) -> {Nt.Nat.fits(a) == True{} : Bool}:
  (_, held) = h
  Al.held.fits(ds, f, a, 1n, a, m, held, L.le.up(1n, a))

def fine.len(-t: A.Sh, -k: Nat, -es: List<&2, A.Row()>, -us: List<&2, A.Old>, -b: Nat, h: A.Blk.fine(A.Blk{t, k, es, us}, b)) -> {A.Els.len(es) == Nt.Flat.size(k) : Nat}:
  ((_, (_, e)), _) = h
  e

def fine.olds(-t: A.Sh, -k: Nat, -es: List<&2, A.Row()>, -us: List<&2, A.Old>, -b: Nat, h: A.Blk.fine(A.Blk{t, k, es, us}, b)) -> A.Olds.fine(A.Sh.r(t), us):
  (_, (_, o)) = h
  o

def in3.els(-t: A.Sh, -k: Nat, -es: List<&2, A.Row()>, -ws: List<&2, Nt.Wd>, -b: Nat, h: Sp.And(A.Is(ws, 1n+b, Nt.Wd.num{Nt.Flat.size(k)}), Sp.And(A.Is(ws, 2n+b, A.Sh.wd(t, b)), A.Els.in(A.Sh.r(t), es, ws, 3n+b)))) -> A.Els.in(A.Sh.r(t), es, ws, 3n+b):
  (_, (_, e)) = h
  e

def find.el(+k: Nat, +ds: List<&2, A.Blk>, +a: Nat, +t: A.Sh, +j: Nat, +b: Nat, +kb: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +ea: List<&2, A.Row()>, +w: A.Row(), +s: Nt.State, +fs: List<&2, Nt.Fun>, found: Find.found(fs), +m: Reads(ds, Nt.State.flat(s)), +steps: Sp.Le(A.Flat.end(Nt.State.flat(s)), k),
  +has: A.Dir.has(ds, b, A.Blk{t, kb, es, us}), h: Al.Block.is(A.Blk{t, kb, es, us}, b, Nt.Flat.ws(Nt.State.flat(s)), A.Dir.end(ds)), +at: {A.Vers.at(us, es, 2n+b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}, +get: {A.Els.get(es, j) == Some{w} : Maybe<&2, A.Row()>}) -> Al.Found(ds, A.Sh.r(t), ea, j, s, Find.run(1n+k, a, t, b, j, s, fs)):
  (+ff, +fo2) = found
  ((+fine, (+top, in3)), _) = h
  +els = {in3.els(t, kb, es, Nt.Flat.ws(Nt.State.flat(s)), b, in3) : A.Els.in(A.Sh.r(t), es, Nt.Flat.ws(Nt.State.flat(s)), 3n+b)}
  +fo = {fine.olds(t, kb, es, us, b, fine) : A.Olds.fine(A.Sh.r(t), us)}
  +f = Nt.State.flat(s)
  +r = A.Sh.r(t)
  +n = Nt.Flat.size(kb)
  +blk = {A.Blk{t, kb, es, us} : A.Blk}
  +x = Place(r, j, b)
  +mm = {reads.memory(ds, f, m) : Al.Memory(ds, f)}
  +links = {reads.linked(ds, f, b, blk, m, has) : A.Olds.linked(t, us, b, ds)}
  +jn = {(%fine.len(t, kb, es, us, b, fine) : Sp.Le(1n+j, _); Ae.get.lt(es, j, w, get)) : Sp.Le(1n+j, n)}
  +whole = {held.block(ds, b, t, kb, es, us, has) : Al.Held(ds, b, 3n+Nat.mul(n, r))}
  +held = {Al.held.less(ds, b, 3n+Nat.mul(n, r), x, r, L.lin([b, Nat.mul(j, r)], L.V{0n}, L.P{L.V{1n}, L.P{L.C{3n}, L.V{0n}}}, [], Unit{}, {==}), Au.place.end(r, j, n, b, jn), whole) : Al.Held(ds, x, r)}
  +here = {(Ae.els.at(r, es, Nt.Flat.ws(f), 3n+b, j, w, els, get), held) : Al.Row.at(ds, r, w, f, x)}
  +in = {Al.held.in(ds, f, x, r, x, mm, held, L.le.up(r, x)) : Sp.Le(x, A.Flat.end(f))}
  +fr = {Al.held.in(ds, f, x, r, r, mm, held, L.lin([r, x], L.V{0n}, L.P{L.V{0n}, L.V{1n}}, [], Unit{}, {==})) : Sp.Le(r, A.Flat.end(f))}
  +cap = {memory.cap(ds, f, mm) : Ft.Cap(Sp.Pages.most(), A.Flat.end(f))}
  +fitb = {Al.held.fits(ds, f, b, 3n+Nat.mul(n, r), 2n+b, mm, whole, L.lin([b, Nat.mul(n, r)], L.P{L.C{2n}, L.V{0n}}, L.P{L.P{L.C{3n}, L.V{1n}}, L.V{0n}}, [], Unit{}, {==})) : {Nt.Nat.fits(2n+b) == True{} : Bool}}
  +fitt = {top.fits(ds, f, A.Olds.top(us, 2n+b), A.Sh.wd(t, b), mm, blk.word(blk, ds, Nt.Flat.ws(f), Al.memory.in(ds, f, mm), A.Olds.top(us, 2n+b), t, b, es, links, has, Al.dir.block(ds, Nt.Flat.ws(f), b, blk, Al.memory.in(ds, f, mm), has), {==}, at.top(us, es, 2n+b))) : {Nt.Nat.fits(A.Olds.top(us, 2n+b)) == True{} : Bool}}
  find.case(k, ds, a, t, j, b, es, us, ea, w, s, fs, ff, cap, in, fr, fitt, top, at, get, here,
    Al.look(k, us, ds, t, b, es, a, ea, j, w, x, s, fs, fo2, mm, fitb, links, fo, K.le.trans(1n+A.Olds.len(us), A.Flat.end(f), k, reads.few(ds, f, b, blk, m, has), steps), at, get, here), Ae.known(Nat.is_eq(A.Olds.top(us, 2n+b), a)))

def find.some(+k: Nat, +ds: List<&2, A.Blk>, +a: Nat, +t: A.Sh, +j: Nat, +b: Nat, +kb: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +ea: List<&2, A.Row()>, +s: Nt.State, +fs: List<&2, Nt.Fun>, found: Find.found(fs), +m: Reads(ds, Nt.State.flat(s)), +steps: Sp.Le(A.Flat.end(Nt.State.flat(s)), k),
  +has: A.Dir.has(ds, b, A.Blk{t, kb, es, us}), +at: {A.Vers.at(us, es, 2n+b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}, x: Hp.Ex(A.Row(), e => {A.Els.get(es, j) == Some{e} : Maybe<&2, A.Row()>})) -> Al.Found(ds, A.Sh.r(t), ea, j, s, Find.run(1n+k, a, t, b, j, s, fs)):
  (+w, get) = x
  find.el(k, ds, a, t, j, b, kb, es, us, ea, w, s, fs, found, m, steps, has, Al.dir.block(ds, Nt.Flat.ws(Nt.State.flat(s)), b, A.Blk{t, kb, es, us}, Al.memory.in(ds, Nt.State.flat(s), reads.memory(ds, Nt.State.flat(s), m)), has), at, get)

# LAW: a run finds the element j of a version, and changes nothing
def find.run(k: Nat, +ds: List<&2, A.Blk>, +a: Nat, +t: A.Sh, +j: Nat, +b: Nat, x: A.Blk, +ea: List<&2, A.Row()>, +s: Nt.State, +fs: List<&2, Nt.Fun>, found: Find.found(fs), +m: Reads(ds, Nt.State.flat(s)), steps: Sp.Le(1n+A.Flat.end(Nt.State.flat(s)), k),
  +has: A.Dir.has(ds, b, x), sh: {A.Blk.sh(x) == t : A.Sh}, +at: {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}, +lt: Sp.Le(1n+j, A.Els.len(ea))) -> Al.Found(ds, A.Sh.r(t), ea, j, s, Find.run(k, a, t, b, j, s, fs)):
  match k x:
    case 0n _:
      K.ff(Al.Found(ds, A.Sh.r(t), ea, j, s, Find.run(0n, a, t, b, j, s, fs)), steps)
    case 1n+(+q) A.Blk{+u, +kb, +es, +us}:
      %sh : Al.Found(ds, A.Sh.r(_), ea, j, s, Find.run(1n+q, a, _, b, j, s, fs))
      find.some(q, ds, a, u, j, b, kb, es, us, ea, s, fs, found, m, steps, has, at, Ae.get.some(es, j, (%Ae.vers.len(us, es, 2n+b, a, ea, at) : Sp.Le(1n+j, _); lt)))
    case 1n+(+q) A.Gap{_}:
      K.none.some(List<&2, A.Row()>, Al.Found(ds, A.Sh.r(t), ea, j, s, Find.run(1n+q, a, t, b, j, s, fs)), ea, at)
    case 1n+(+q) A.Log{_, _}:
      K.none.some(List<&2, A.Row()>, Al.Found(ds, A.Sh.r(t), ea, j, s, Find.run(1n+q, a, t, b, j, s, fs)), ea, at)
