# arrays: an element of a version
# ===============================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./arr_spec.bend as A
import ./arr_mem.bend as Am
import ./arr_els.bend as Ae
import ./arr_ops.bend as Ao

# The words of a directory
# ------------------------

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

def has.low(ds: List<&2, A.Blk>, +b: Nat, +x: A.Blk, has: A.Dir.has(ds, b, x)) -> Sp.Le(Nat.add(A.Blk.size(x), b), A.Dir.end(ds)):
  match ds has:
    case Nil{} h:
      Empty.absurd(Sp.Le(Nat.add(A.Blk.size(x), b), 8n), h)
    case Con{+y, +rest} Inl{Tuple{e, g}}:
      %e : Sp.Le(Nat.add(A.Blk.size(x), _), Nat.add(A.Blk.size(y), A.Dir.end(rest)))
      %g : Sp.Le(Nat.add(A.Blk.size(_), A.Dir.end(rest)), Nat.add(A.Blk.size(y), A.Dir.end(rest)))
      K.le.refl(Nat.add(A.Blk.size(y), A.Dir.end(rest)))
    case Con{+y, +rest} Inr{h}:
      K.le.trans(Nat.add(A.Blk.size(x), b), A.Dir.end(rest), Nat.add(A.Blk.size(y), A.Dir.end(rest)), has.low(rest, b, x, h), L.le.up(A.Blk.size(y), A.Dir.end(rest)))

def has.from(ds: List<&2, A.Blk>, +b: Nat, +x: A.Blk, has: A.Dir.has(ds, b, x)) -> Sp.Le(8n, b):
  match ds has:
    case Nil{} e:
      Empty.absurd(Sp.Le(8n, b), e)
    case Con{_, +rest} Inl{Tuple{e, _}}:
      %e : Sp.Le(8n, _)
      Am.end.low(rest)
    case Con{_, +rest} Inr{h}:
      has.from(rest, b, x, h)

# the n words from z on are in one block or chunk of ds
def Held(+ds: List<&2, A.Blk>, +z: Nat, +n: Nat) -> Data:
  Hp.Ex(Nat, c => Hp.Ex(A.Blk, y => Sp.And(A.Dir.has(ds, c, y), Sp.And({A.Blk.is_gap(y) == False{} : Bool}, Sp.And(Sp.Le(c, z), Sp.Le(Nat.add(n, z), Nat.add(A.Blk.size(y), c)))))))

def held.less(+ds: List<&2, A.Blk>, +z: Nat, +n: Nat, +x: Nat, +m: Nat, +a: Sp.Le(z, x), +b: Sp.Le(Nat.add(m, x), Nat.add(n, z)), h: Held(ds, z, n)) -> Held(ds, x, m):
  (+c, (+y, (has, (g, (l, u))))) = h
  (c, (y, (has, (g, (K.le.trans(c, z, x, l, a), K.le.trans(Nat.add(m, x), Nat.add(n, z), Nat.add(A.Blk.size(y), c), b, u))))))

def held.low(+ds: List<&2, A.Blk>, +z: Nat, +n: Nat, h: Held(ds, z, n)) -> Sp.Le(8n, z):
  (+c, (+y, (has, (_, (l, _))))) = h
  K.le.trans(8n, c, z, has.from(ds, c, y, has), l)

def held.high(+ds: List<&2, A.Blk>, +z: Nat, +n: Nat, h: Held(ds, z, n)) -> Sp.Le(Nat.add(n, z), A.Dir.end(ds)):
  (+c, (+y, (has, (_, (_, u))))) = h
  K.le.trans(Nat.add(n, z), Nat.add(A.Blk.size(y), c), A.Dir.end(ds), u, has.low(ds, c, y, has))

# the words of a version of the log
def ents.up(+x: A.Ent, +q: Nat, +ws: List<&2, Nt.Wd>, +c: Nat, +a: Nat, +e: A.Ent, h: Sp.And(A.Ent.in(e, ws, a), Sp.And(Sp.Le(3n+c, a), Sp.Le(Nat.add(A.Ent.size(e), a), q)))) -> Sp.And(A.Ent.in(e, ws, a), Sp.And(Sp.Le(3n+c, a), Sp.Le(Nat.add(A.Ent.size(e), a), Nat.add(A.Ent.size(x), q)))):
  (i, (l, u)) = h
  (i, (l, K.le.trans(Nat.add(A.Ent.size(e), a), q, Nat.add(A.Ent.size(x), q), u, L.le.up(A.Ent.size(x), q))))

def ents.word(vs: List<&2, A.Ent>, +ws: List<&2, Nt.Wd>, +c: Nat, +a: Nat, +e: A.Ent, in: A.Ents.in(vs, ws, c), h: A.Ents.has(vs, c, a, e)) -> Sp.And(A.Ent.in(e, ws, a), Sp.And(Sp.Le(3n+c, a), Sp.Le(Nat.add(A.Ent.size(e), a), A.Ents.end(vs, c)))):
  match vs in h:
    case Nil{} _ g:
      Empty.absurd(Sp.And(A.Ent.in(e, ws, a), Sp.And(Sp.Le(3n+c, a), Sp.Le(Nat.add(A.Ent.size(e), a), 3n+c))), g)
    case Con{+x, +rest} Tuple{i, _} Inl{Tuple{g, k}}:
      +q = A.Ents.end(rest, c)
      %g : Sp.And(A.Ent.in(e, ws, _), Sp.And(Sp.Le(3n+c, _), Sp.Le(Nat.add(A.Ent.size(e), _), Nat.add(A.Ent.size(x), q))))
      %k : Sp.And(A.Ent.in(_, ws, q), Sp.And(Sp.Le(3n+c, q), Sp.Le(Nat.add(A.Ent.size(_), q), Nat.add(A.Ent.size(x), q))))
      (i, (Am.ents.low(rest, c), K.le.refl(Nat.add(A.Ent.size(x), q))))
    case Con{+x, +rest} Tuple{_, more} Inr{g}:
      +q = A.Ents.end(rest, c)
      ents.up(x, q, ws, c, a, e, ents.word(rest, ws, c, a, e, more, g))

def logs.word.of(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +a: Nat, +e: A.Ent, +c: Nat, +n: Nat, +vs: List<&2, A.Ent>, has: A.Dir.has(ds, c, A.Log{n, vs}), +fine: Sp.Le(A.Ents.end(vs, c), 3n+Nat.add(n, c)),
  h: Sp.And(A.Ent.in(e, ws, a), Sp.And(Sp.Le(3n+c, a), Sp.Le(Nat.add(A.Ent.size(e), a), A.Ents.end(vs, c))))) -> Sp.And(A.Ent.in(e, ws, a), Held(ds, a, A.Ent.size(e))):
  (i, (l, u)) = h
  (i, (c, (A.Log{n, vs}, (has, ({==}, (L.lin([c, a], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (l, Unit{}), {==}), K.le.trans(Nat.add(A.Ent.size(e), a), A.Ents.end(vs, c), 3n+Nat.add(n, c), u, fine)))))))

def logs.word.in(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +a: Nat, +e: A.Ent, +c: Nat, +n: Nat, +vs: List<&2, A.Ent>, has: A.Dir.has(ds, c, A.Log{n, vs}), h: A.Ents.has(vs, c, a, e), b: Block.is(A.Log{n, vs}, c, ws, A.Dir.end(ds))) -> Sp.And(A.Ent.in(e, ws, a), Held(ds, a, A.Ent.size(e))):
  (((fine, _), (_, (_, (_, in)))), _) = b
  logs.word.of(ds, ws, a, e, c, n, vs, has, fine, ents.word(vs, ws, c, a, e, in, h))

def logs.word(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +a: Nat, +e: A.Ent, +in: A.Dir.in(ds, ws), h: A.Dir.logs(ds, a, e)) -> Sp.And(A.Ent.in(e, ws, a), Held(ds, a, A.Ent.size(e))):
  (+c, (+n, (+vs, (+has, g)))) = h
  logs.word.in(ds, ws, a, e, c, n, vs, has, g, dir.block(ds, ws, c, A.Log{n, vs}, in, has))

# a number below the end of the memory
def fit(+f: Nt.Wd, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +x: Nat, +h: Ao.In(f, x)) -> {Nt.Nat.fits(x) == True{} : Bool}:
  Ft.below(x, A.Flat.end(f), c, L.lin([x, A.Flat.end(f)], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], (h, Unit{}), {==}))

# Rt.array.old
# ------------

# the element j as the version a had it, when the version q, not older, has it at e
def Old.run(+k: Nat, +a: Nat, +q: Nat, +j: Nat, +e: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.array.old()}, [Nt.Wd.adr{a}, Nt.Wd.num{q}, Nt.Wd.num{j}, Nt.Wd.adr{e}], s, fs)

def Old.found(+fs: List<&2, Nt.Fun>) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.old()}) == Some{Rt.Fun.array.old()} : Maybe<&2, Nt.Fun>}

# the fields v of an element are at z, in ds
def Row.at(+ds: List<&2, A.Blk>, +r: Nat, +v: A.Row(), +f: Nt.Wd, +z: Nat) -> Data:
  Sp.And(A.Row.in(v, Nt.Flat.ws(f), z), Held(ds, z, r))

# the run gives the address of the fields v
def Gives(+ds: List<&2, A.Blk>, +r: Nat, +v: A.Row(), +f: Nt.Wd, +s: Nt.State, +u: Nt.Res) -> Data:
  Hp.Ex(Nat, z => Sp.And(Row.at(ds, r, v, f, z), {u == Nt.Res.ret{Nt.Wd.adr{z}, s} : Nt.Res}))

# the run finds the element j of ea
def Found(+ds: List<&2, A.Blk>, +r: Nat, +ea: List<&2, A.Row()>, +j: Nat, +s: Nt.State, +u: Nt.Res) -> Data:
  Hp.Ex(A.Row(), v => Sp.And({A.Els.get(ea, j) == Some{v} : Maybe<&2, A.Row()>}, Gives(ds, r, v, Nt.State.flat(s), s, u)))

# what a run needs of the memory
def Memory(+ds: List<&2, A.Blk>, +f: Nt.Wd) -> Data:
  Sp.And(A.Dir.in(ds, Nt.Flat.ws(f)), Sp.And(Sp.Le(A.Dir.end(ds), A.Flat.end(f)), Ft.Cap(Sp.Pages.most(), A.Flat.end(f))))

def memory.in(-ds: List<&2, A.Blk>, -f: Nt.Wd, m: Memory(ds, f)) -> A.Dir.in(ds, Nt.Flat.ws(f)):
  (in, _) = m
  in

def held.in(+ds: List<&2, A.Blk>, +f: Nt.Wd, +z: Nat, +n: Nat, +x: Nat, m: Memory(ds, f), +h: Held(ds, z, n), +le: Sp.Le(x, Nat.add(n, z))) -> Sp.Le(x, A.Flat.end(f)):
  (_, (up, _)) = m
  K.le.trans(x, Nat.add(n, z), A.Flat.end(f), le, K.le.trans(Nat.add(n, z), A.Dir.end(ds), A.Flat.end(f), held.high(ds, z, n, h), up))

def held.fits(+ds: List<&2, A.Blk>, +f: Nt.Wd, +z: Nat, +n: Nat, +x: Nat, +m: Memory(ds, f), +h: Held(ds, z, n), +le: Sp.Le(x, Nat.add(n, z))) -> {Nt.Nat.fits(x) == True{} : Bool}:
  (_, (_, c)) = m
  Ft.below(x, A.Flat.end(f), c, held.in(ds, f, z, n, x, m, h, le))

# the test whether the version at the number q is a
def is.at(+q: Nat, +a: Nat, +b: Bool, fit: {Nt.Nat.fits(q) == True{} : Bool}, e: {Nat.is_eq(q, a) == b : Bool}) -> {Nt.Exp.test.run(Nt.Test.eq{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{q}), Some{Nt.Wd.adr{a}}) == Some{b} : Maybe<&2, Bool>}:
  Ao.test.at(Nt.Test.eq{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{q}), Some{Nt.Wd.adr{a}}, Nt.Wd.adr{q}, Nt.Wd.adr{a}, Some{b}, Ao.plus(0n, q, q, K.add.zero(q), fit), {==}, O.some(Bool, Nat.is_eq(q, a), b, e))

# the version q is a
def old.here(+k: Nat, +a: Nat, +q: Nat, +j: Nat, +e: Nat, s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Old.found(fs), fit: {Nt.Nat.fits(q) == True{} : Bool}, eq: {Nat.is_eq(q, a) == True{} : Bool}) -> {Old.run(1n+k, a, q, j, e, s, fs) == Nt.Res.ret{Nt.Wd.adr{e}, s} : Nt.Res}:
  match s:
    case Nt.State{+mm, +gs, +pages, +max, +oks}:
      +s1 = {Nt.State{mm, gs, pages, max, oks} : Nt.State}
      D.fun.run(Rt.Fun.array.old(), k, [Nt.Wd.adr{a}, Nt.Wd.num{q}, Nt.Wd.num{j}, Nt.Wd.adr{e}], s1, fs, Nt.Res.ret{Nt.Wd.adr{e}, s1}, found, {==},
        Inl{(is.at(q, a, True{}, fit, eq), (Nt.Wd.adr{e}, ({==}, {==})))})

# where the fields are as the version before q has them
def Next(b: Bool, q: Nat, e: Nat) -> Nat:
  match b:
    case True{}:
      3n+q
    case False{}:
      e

def next.exp(b: Bool, +q: Nat, +e: Nat, +i: Nat, +j: Nat, h: {Nat.is_eq(i, j) == b : Bool}, fit: {Nt.Nat.fits(3n+q) == True{} : Bool}) ->
  {Nt.Exp.if.run(Nt.Test.run(Nt.Test.eq{}, Nt.Wd.num{i}, Nt.Wd.num{j}), Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{3n}}, Some{Nt.Wd.num{q}}), Some{Nt.Wd.adr{e}}) == Some{Nt.Wd.adr{Next(b, q, e)}} : Maybe<&2, Nt.Wd>}:
  match b h:
    case True{} g:
      %Equal.sym(Bool, Nat.is_eq(i, j), True{}, g) : {Nt.Exp.if.run(Some{_}, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{3n}}, Some{Nt.Wd.num{q}}), Some{Nt.Wd.adr{e}}) == Some{Nt.Wd.adr{3n+q}} : Maybe<&2, Nt.Wd>}
      Ao.plus(3n, q, 3n+q, L.ring([q], L.P{L.V{0n}, L.C{3n}}, L.P{L.C{3n}, L.V{0n}}, {==}, {==}), fit)
    case False{} g:
      %Equal.sym(Bool, Nat.is_eq(i, j), False{}, g) : {Nt.Exp.if.run(Some{_}, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{3n}}, Some{Nt.Wd.num{q}}), Some{Nt.Wd.adr{e}}) == Some{Nt.Wd.adr{e}} : Maybe<&2, Nt.Wd>}
      {==}

# the version q is not a: it comes after the version p, and replaced the element i
def old.step(+k: Nat, +a: Nat, +q: Nat, +j: Nat, +e: Nat, +p: Nat, +i: Nat, +b: Bool, s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +n: Nat, +found: Old.found(fs), +m: Memory(ds, Nt.State.flat(s)), +held: Held(ds, q, 3n+n), eq: {Nat.is_eq(q, a) == False{} : Bool}, +eb: {Nat.is_eq(i, j) == b : Bool},
  +one: A.Is(Nt.Flat.ws(Nt.State.flat(s)), 1n+q, Nt.Wd.num{p}), +two: A.Is(Nt.Flat.ws(Nt.State.flat(s)), 2n+q, Nt.Wd.num{i})) -> {Old.run(1n+k, a, q, j, e, s, fs) == Old.run(k, a, p, j, Next(b, q, e), s, fs) : Nt.Res}:
  match s:
    case Nt.State{+mm, +gs, +pages, +max, +oks}:
      +s1 = {Nt.State{mm, gs, pages, max, oks} : Nt.State}
      +f = Nt.State.flat(s1)
      +up = A.Flat.end(f)
      +args = {[Nt.Wd.adr{a}, Nt.Wd.num{q}, Nt.Wd.num{j}, Nt.Wd.adr{e}] : List<&2, Nt.Wd>}
      +f0 = {held.fits(ds, f, q, 3n+n, q, m, held, L.lin([q, n], L.V{0n}, L.P{L.P{L.C{3n}, L.V{1n}}, L.V{0n}}, [], Unit{}, {==})) : {Nt.Nat.fits(q) == True{} : Bool}}
      +f1 = {held.fits(ds, f, q, 3n+n, 1n+q, m, held, L.lin([q, n], L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{3n}, L.V{1n}}, L.V{0n}}, [], Unit{}, {==})) : {Nt.Nat.fits(1n+q) == True{} : Bool}}
      +f2 = {held.fits(ds, f, q, 3n+n, 2n+q, m, held, L.lin([q, n], L.P{L.C{2n}, L.V{0n}}, L.P{L.P{L.C{3n}, L.V{1n}}, L.V{0n}}, [], Unit{}, {==})) : {Nt.Nat.fits(2n+q) == True{} : Bool}}
      +f3 = {held.fits(ds, f, q, 3n+n, 3n+q, m, held, L.lin([q, n], L.P{L.C{3n}, L.V{0n}}, L.P{L.P{L.C{3n}, L.V{1n}}, L.V{0n}}, [], Unit{}, {==})) : {Nt.Nat.fits(3n+q) == True{} : Bool}}
      +l2 = {held.in(ds, f, q, 3n+n, 2n+q, m, held, L.lin([q, n], L.P{L.C{2n}, L.V{0n}}, L.P{L.P{L.C{3n}, L.V{1n}}, L.V{0n}}, [], Unit{}, {==})) : Sp.Le(2n+q, up)}
      +l3 = {held.in(ds, f, q, 3n+n, 3n+q, m, held, L.lin([q, n], L.P{L.C{3n}, L.V{0n}}, L.P{L.P{L.C{3n}, L.V{1n}}, L.V{0n}}, [], Unit{}, {==})) : Sp.Le(3n+q, up)}
      +nx = Nt.Exp.if.run(Nt.Test.run(Nt.Test.eq{}, Nt.Wd.num{i}, Nt.Wd.num{j}), Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{3n}}, Some{Nt.Wd.num{q}}), Some{Nt.Wd.adr{e}})
      D.fun.run(Rt.Fun.array.old(), k, args, s1, fs, Old.run(k, a, p, j, Next(b, q, e), s1, fs), found, {==},
        Inr{(is.at(q, a, False{}, f0, eq), (Nt.Wd.num{p}, (Ao.fetch(s1, f, Nt.State.exp(s1, Rt.Adr(1n, Rt.L(1n)), args), 1n+q, Nt.Wd.num{p}, {==}, Ao.plus(1n, q, 1n+q, L.ring([q], L.P{L.V{0n}, L.C{1n}}, L.P{L.C{1n}, L.V{0n}}, {==}, {==}), f1), l2, one),
          (Nt.Wd.num{i}, (Ao.fetch(s1, f, Nt.State.exp(s1, Rt.Adr(2n, Rt.L(1n)), args), 2n+q, Nt.Wd.num{i}, {==}, Ao.plus(2n, q, 2n+q, L.ring([q], L.P{L.V{0n}, L.C{2n}}, L.P{L.C{2n}, L.V{0n}}, {==}, {==}), f2), l3, two),
            ([Nt.Wd.adr{a}, Nt.Wd.num{p}, Nt.Wd.num{j}, Nt.Wd.adr{Next(b, q, e)}], (Ao.cons(Some{Nt.Wd.adr{a}}, Nt.Wd.adr{a}, Nt.Wds.cons(Some{Nt.Wd.num{p}}, Nt.Wds.cons(Some{Nt.Wd.num{j}}, Nt.Wds.cons(nx, Some{Nil{}}))), [Nt.Wd.num{p}, Nt.Wd.num{j}, Nt.Wd.adr{Next(b, q, e)}], {==},
              (%Equal.sym(Maybe<&2, Nt.Wd>, nx, Some{Nt.Wd.adr{Next(b, q, e)}}, next.exp(b, q, e, i, j, eb, f3)) : {Nt.Wds.cons(Some{Nt.Wd.num{p}}, Nt.Wds.cons(Some{Nt.Wd.num{j}}, Nt.Wds.cons(_, Some{Nil{}}))) == Some{[Nt.Wd.num{p}, Nt.Wd.num{j}, Nt.Wd.adr{Next(b, q, e)}]} : Maybe<&2, List<&2, Nt.Wd>>}; {==})), {==})))))))})

# The element
# -----------

# the element w of es, at e, is the one of ea
def found.here(+ds: List<&2, A.Blk>, +r: Nat, +es: List<&2, A.Row()>, +ea: List<&2, A.Row()>, +j: Nat, +w: A.Row(), +e: Nat, +s: Nt.State, +u: Nt.Res, get: {A.Els.get(es, j) == Some{w} : Maybe<&2, A.Row()>}, at: Row.at(ds, r, w, Nt.State.flat(s), e), same: {es == ea : List<&2, A.Row()>}, run: {u == Nt.Res.ret{Nt.Wd.adr{e}, s} : Nt.Res}) -> Found(ds, r, ea, j, s, u):
  (w, ((%same : {A.Els.get(_, j) == Some{w} : Maybe<&2, A.Row()>}; get), (e, (at, run))))

def found.move(+ds: List<&2, A.Blk>, +r: Nat, +ea: List<&2, A.Row()>, +j: Nat, +s: Nt.State, +u: Nt.Res, +v: Nt.Res, e: {v == u : Nt.Res}, h: Found(ds, r, ea, j, s, u)) -> Found(ds, r, ea, j, s, v):
  %Equal.sym(Nt.Res, v, u, e) : Found(ds, r, ea, j, s, _)
  h

# the version q, whose words are known, replaced the element i, which was x: the run goes on to the version p
def look.next(b: Bool, +k: Nat, +ds: List<&2, A.Blk>, +t: A.Sh, +ab: Nat, +es: List<&2, A.Row()>, +a: Nat, +ea: List<&2, A.Row()>, +j: Nat, +w: A.Row(), +e: Nat, +q: Nat, +p: Nat, +i: Nat, +x: A.Row(), +s: Nt.State, +fs: List<&2, Nt.Fun>,
  +found: Old.found(fs), +m: Memory(ds, Nt.State.flat(s)), +len: {List.length(&2, Nt.Wd, x) == A.Sh.r(t) : Nat}, eq: {Nat.is_eq(q, a) == False{} : Bool}, +eb: {Nat.is_eq(i, j) == b : Bool}, +get: {A.Els.get(es, j) == Some{w} : Maybe<&2, A.Row()>}, +here: Row.at(ds, A.Sh.r(t), w, Nt.State.flat(s), e),
  h: Sp.And(A.Ent.in(A.Ent{t, ab, p, i, x}, Nt.Flat.ws(Nt.State.flat(s)), q), Held(ds, q, 3n+List.length(&2, Nt.Wd, x))),
  ih: @+w2: A.Row() -> @+e2: Nat -> {A.Els.get(A.Els.set(es, i, x), j) == Some{w2} : Maybe<&2, A.Row()>} -> Row.at(ds, A.Sh.r(t), w2, Nt.State.flat(s), e2) -> Found(ds, A.Sh.r(t), ea, j, s, Old.run(k, a, p, j, e2, s, fs))) ->
  Found(ds, A.Sh.r(t), ea, j, s, Old.run(1n+k, a, q, j, e, s, fs)):
  match b eb h:
    case True{} +e1 Tuple{Tuple{_, Tuple{one, Tuple{two, row}}}, +held}:
      +n = List.length(&2, Nt.Wd, x)
      +g = {(%Equal.sym(Nat, i, j, K.eq.nat(i, j, e1)) : {A.Els.get(es, _) == Some{w} : Maybe<&2, A.Row()>}; get) : {A.Els.get(es, i) == Some{w} : Maybe<&2, A.Row()>}}
      found.move(ds, A.Sh.r(t), ea, j, s, Old.run(k, a, p, j, 3n+q, s, fs), Old.run(1n+k, a, q, j, e, s, fs), old.step(k, a, q, j, e, p, i, True{}, s, fs, ds, n, found, m, held, eq, e1, one, two),
        ih(x, 3n+q, (%K.eq.nat(i, j, e1) : {A.Els.get(A.Els.set(es, i, x), _) == Some{x} : Maybe<&2, A.Row()>}; Ae.get.same(es, i, x, w, g)), (row, (%len : Held(ds, 3n+q, _); held.less(ds, q, 3n+n, 3n+q, n, L.lin([q], L.V{0n}, L.P{L.C{3n}, L.V{0n}}, [], Unit{}, {==}), L.lin([q, n], L.P{L.V{1n}, L.P{L.C{3n}, L.V{0n}}}, L.P{L.P{L.C{3n}, L.V{1n}}, L.V{0n}}, [], Unit{}, {==}), held)))))
    case False{} +e1 Tuple{Tuple{_, Tuple{one, Tuple{two, _}}}, +held}:
      found.move(ds, A.Sh.r(t), ea, j, s, Old.run(k, a, p, j, e, s, fs), Old.run(1n+k, a, q, j, e, s, fs), old.step(k, a, q, j, e, p, i, False{}, s, fs, ds, List.length(&2, Nt.Wd, x), found, m, held, eq, e1, one, two),
        ih(w, e, Equal.trans(Maybe<&2, A.Row()>, A.Els.get(A.Els.set(es, i, x), j), A.Els.get(es, j), Some{w}, Ae.get.other(es, i, j, x, e1), get), here))

def look.case(+k: Nat, +ds: List<&2, A.Blk>, +r: Nat, +es: List<&2, A.Row()>, +p: Nat, +a: Nat, +ea: List<&2, A.Row()>, +j: Nat, +w: A.Row(), +e: Nat, +u: A.Old, +rest: List<&2, A.Old>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Old.found(fs), +fit: {Nt.Nat.fits(A.Old.adr(u)) == True{} : Bool},
  +at: {A.Vers.at(Con{u, rest}, es, p, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}, +get: {A.Els.get(es, j) == Some{w} : Maybe<&2, A.Row()>}, here: Row.at(ds, r, w, Nt.State.flat(s), e), b: Ae.Known(Nat.is_eq(A.Old.adr(u), a)),
  go: {Nat.is_eq(A.Old.adr(u), a) == False{} : Bool} -> {A.Vers.at(rest, A.Els.undo(es, u), p, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>} -> Found(ds, r, ea, j, s, Old.run(1n+k, a, A.Old.adr(u), j, e, s, fs))) -> Found(ds, r, ea, j, s, Old.run(1n+k, a, A.Old.adr(u), j, e, s, fs)):
  match b:
    case Inl{+g}:
      found.here(ds, r, es, ea, j, w, e, s, Old.run(1n+k, a, A.Old.adr(u), j, e, s, fs), get, here, Ae.pick.yes(Nat.is_eq(A.Old.adr(u), a), es, A.Vers.at(rest, A.Els.undo(es, u), p, a), ea, g, at), old.here(k, a, A.Old.adr(u), j, e, s, fs, found, fit, g))
    case Inr{+g}:
      go(g, Ae.pick.no(Nat.is_eq(A.Old.adr(u), a), es, A.Vers.at(rest, A.Els.undo(es, u), p, a), ea, g, at))

def look.first(+k: Nat, +ds: List<&2, A.Blk>, +r: Nat, +es: List<&2, A.Row()>, +p: Nat, +a: Nat, +ea: List<&2, A.Row()>, +j: Nat, +w: A.Row(), +e: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Old.found(fs), +fit: {Nt.Nat.fits(p) == True{} : Bool},
  +get: {A.Els.get(es, j) == Some{w} : Maybe<&2, A.Row()>}, here: Row.at(ds, r, w, Nt.State.flat(s), e), h: Sp.And({p == a : Nat}, {es == ea : List<&2, A.Row()>})) -> Found(ds, r, ea, j, s, Old.run(1n+k, a, p, j, e, s, fs)):
  (g, same) = h
  found.here(ds, r, es, ea, j, w, e, s, Old.run(1n+k, a, p, j, e, s, fs), get, here, same, old.here(k, a, p, j, e, s, fs, found, fit, (%g : {Nat.is_eq(p, _) == True{} : Bool}; K.eq.refl(p))))

# LAW: from the newest version on, where the element j is w at e, the run goes back to the version a, and finds the element j as it was
def look(k: Nat, us: List<&2, A.Old>, +ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, +es: List<&2, A.Row()>, +a: Nat, +ea: List<&2, A.Row()>, +j: Nat, +w: A.Row(), +e: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Old.found(fs), +m: Memory(ds, Nt.State.flat(s)), +fit: {Nt.Nat.fits(2n+b) == True{} : Bool},
  links: A.Olds.linked(t, us, b, ds), rows: A.Olds.fine(A.Sh.r(t), us), few: Sp.Le(1n+A.Olds.len(us), k), +at: {A.Vers.at(us, es, 2n+b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}, +get: {A.Els.get(es, j) == Some{w} : Maybe<&2, A.Row()>}, +here: Row.at(ds, A.Sh.r(t), w, Nt.State.flat(s), e)) ->
  Found(ds, A.Sh.r(t), ea, j, s, Old.run(k, a, A.Olds.top(us, 2n+b), j, e, s, fs)):
  match k us links rows:
    case 0n +us0 _ _:
      K.ff(Found(ds, A.Sh.r(t), ea, j, s, Old.run(0n, a, A.Olds.top(us0, 2n+b), j, e, s, fs)), few)
    case 1n+(+q) Nil{} _ _:
      look.first(q, ds, A.Sh.r(t), es, 2n+b, a, ea, j, w, e, s, fs, found, fit, get, here, Ae.vers.first(2n+b, a, es, ea, at, Ae.known(Nat.is_eq(2n+b, a))))
    case 1n+(+q) Con{A.Old{+x, +i, +v}, +rest} Tuple{lg, +more} Tuple{Tuple{+len, _}, +rows2}:
      +ent = {A.Ent{t, b, A.Olds.top(rest, 2n+b), i, v} : A.Ent}
      +ws = Nt.Flat.ws(Nt.State.flat(s))
      +h = {logs.word(ds, ws, x, ent, memory.in(ds, Nt.State.flat(s), m), lg) : Sp.And(A.Ent.in(ent, ws, x), Held(ds, x, 3n+List.length(&2, Nt.Wd, v)))}
      look.case(q, ds, A.Sh.r(t), es, 2n+b, a, ea, j, w, e, A.Old{x, i, v}, rest, s, fs, found, held.fits(ds, Nt.State.flat(s), x, 3n+List.length(&2, Nt.Wd, v), x, m, L.snd(A.Ent.in(ent, ws, x), Held(ds, x, 3n+List.length(&2, Nt.Wd, v)), h), L.le.up(3n+List.length(&2, Nt.Wd, v), x)), at, get, here, Ae.known(Nat.is_eq(x, a)),
        ne => +at2 => look.next(Nat.is_eq(i, j), q, ds, t, b, es, a, ea, j, w, e, x, A.Olds.top(rest, 2n+b), i, v, s, fs, found, m, len, ne, {==}, get, here, h,
          +w2 => +e2 => +g2 => +h2 => look(q, rest, ds, t, b, A.Els.set(es, i, v), a, ea, j, w2, e2, s, fs, found, m, fit, more, rows2, few, at2, g2, h2)))
