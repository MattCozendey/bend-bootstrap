# arrays: directories that grow
# =============================

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./arr_spec.bend as A
import ./arr_mem.bend as Am
import ./arr_els.bend as Ae
import ./arr_look.bend as Al
import ./arr_get.bend as Ag
import ./arr_push.bend as Au

# What stays
# ----------

def olds.refl(+es: List<&2, A.El>, us: List<&2, A.Old>) -> A.Olds.after(es, us, us, es):
  match us:
    case Nil{}:
      ({==}, {==})
    case Con{_, _}:
      Inl{({==}, {==})}

def blk.refl(x: A.Blk) -> A.Blk.after(x, x):
  match x:
    case A.Blk{_, _, +es, +us}:
      (({==}, {==}), olds.refl(es, us))

def blks.refl(ds: List<&2, A.Blk>) -> A.Blks.after(ds, ds):
  match ds:
    case Nil{}:
      Unit{}
    case Con{x, rest}:
      (blk.refl(x), blks.refl(rest))

def after.blks(+ds: List<&2, A.Blk>, xs: List<&2, A.Blk>, h: A.Blks.after(ds, xs)) -> A.Dir.after(ds, xs):
  match xs:
    case Nil{}:
      h
    case Con{_, _}:
      Inl{h}

def after.refl(+ds: List<&2, A.Blk>) -> A.Dir.after(ds, ds):
  after.blks(ds, ds, blks.refl(ds))

# a new block
def after.new(+ds: List<&2, A.Blk>, +x: A.Blk, +xs: List<&2, A.Blk>, h: A.Dir.after(ds, xs)) -> A.Dir.after(ds, Con{x, xs}):
  Inr{h}

# versions that are there stay
def sees.up(+r: Nat, +v: A.Old, +rest: List<&2, A.Old>, +fs: List<&2, A.El>, +p: Nat, +a: Nat, +ea: List<&2, A.El>, h: Sp.And({A.Vers.at(r, rest, A.Els.undo(fs, v), p, a) == Some{ea} : Maybe<&2, List<&2, A.El>>}, Sp.Le(a, A.Olds.top(r, rest, p)))) ->
  Sp.And({A.Vers.at(r, Con{v, rest}, fs, p, a) == Some{ea} : Maybe<&2, List<&2, A.El>>}, Sp.Le(a, 2n+Nat.add(r, A.Olds.top(r, rest, p)))):
  (at, +le) = h
  +t = A.Olds.top(r, rest, p)
  ((%Equal.sym(Bool, Nat.is_eq(2n+Nat.add(r, t), a), False{}, M.ne.gt(2n+Nat.add(r, t), a, L.lin([a, t, r], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{2n}, L.P{L.V{2n}, L.V{1n}}}, [L.F{L.V{0n}, L.V{1n}}], (le, Unit{}), {==}))) : {A.Pick(_, fs, A.Vers.at(r, rest, A.Els.undo(fs, v), p, a)) == Some{ea} : Maybe<&2, List<&2, A.El>>}; at),
    L.lin([a, t, r], L.V{0n}, L.P{L.C{2n}, L.P{L.V{2n}, L.V{1n}}}, [L.F{L.V{0n}, L.V{1n}}], (le, Unit{}), {==}))

def olds.sees(+r: Nat, +es: List<&2, A.El>, +us: List<&2, A.Old>, vs: List<&2, A.Old>, +fs: List<&2, A.El>, +p: Nat, +a: Nat, +ea: List<&2, A.El>, h: A.Olds.after(es, us, vs, fs), +at: {A.Vers.at(r, us, es, p, a) == Some{ea} : Maybe<&2, List<&2, A.El>>}) ->
  Sp.And({A.Vers.at(r, vs, fs, p, a) == Some{ea} : Maybe<&2, List<&2, A.El>>}, Sp.Le(a, A.Olds.top(r, vs, p))):
  match vs h:
    case Nil{} Tuple{e, g}:
      %e : Sp.And({A.Vers.at(r, Nil{}, _, p, a) == Some{ea} : Maybe<&2, List<&2, A.El>>}, Sp.Le(a, p))
      %g : Sp.And({A.Vers.at(r, _, es, p, a) == Some{ea} : Maybe<&2, List<&2, A.El>>}, Sp.Le(a, A.Olds.top(r, _, p)))
      (at, L.snd(Sp.Le(p, a), Sp.Le(a, A.Olds.top(r, us, p)), Ae.vers.le(r, us, es, p, a, ea, at)))
    case Con{+v, +rest} Inl{Tuple{e, g}}:
      %e : Sp.And({A.Vers.at(r, Con{v, rest}, _, p, a) == Some{ea} : Maybe<&2, List<&2, A.El>>}, Sp.Le(a, A.Olds.top(r, Con{v, rest}, p)))
      %g : Sp.And({A.Vers.at(r, _, es, p, a) == Some{ea} : Maybe<&2, List<&2, A.El>>}, Sp.Le(a, A.Olds.top(r, _, p)))
      (at, L.snd(Sp.Le(p, a), Sp.Le(a, A.Olds.top(r, us, p)), Ae.vers.le(r, us, es, p, a, ea, at)))
    case Con{+v, +rest} Inr{more}:
      sees.up(r, v, rest, fs, p, a, ea, olds.sees(r, es, us, rest, A.Els.undo(fs, v), p, a, ea, more, at))

def blk.sees(x: A.Blk, y: A.Blk, +b: Nat, +a: Nat, +ea: List<&2, A.El>, +h: A.Blk.after(x, y), at: {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.El>>}) -> {A.Blk.at(y, b, a) == Some{ea} : Maybe<&2, List<&2, A.El>>}:
  match x y h:
    case A.Blk{+t, +k, +es, +us} A.Blk{+u, +j, +fs, +vs} Tuple{Tuple{+g, +e}, more}:
      +r = A.Sh.r(t)
      +p = A.Block.first(r, Nt.Flat.size(k), b)
      %e : {A.Vers.at(A.Sh.r(u), vs, fs, A.Block.first(A.Sh.r(u), Nt.Flat.size(_), b), a) == Some{ea} : Maybe<&2, List<&2, A.El>>}
      %g : {A.Vers.at(A.Sh.r(_), vs, fs, A.Block.first(A.Sh.r(_), Nt.Flat.size(k), b), a) == Some{ea} : Maybe<&2, List<&2, A.El>>}
      L.fst({A.Vers.at(r, vs, fs, p, a) == Some{ea} : Maybe<&2, List<&2, A.El>>}, Sp.Le(a, A.Olds.top(r, vs, p)), olds.sees(r, es, us, vs, fs, p, a, ea, more, at))

def blk.sh(x: A.Blk, y: A.Blk, h: A.Blk.after(x, y)) -> {A.Blk.sh(x) == A.Blk.sh(y) : A.Sh}:
  match x y h:
    case A.Blk{_, _, _, _} A.Blk{_, _, _, _} Tuple{Tuple{g, _}, _}:
      g

def blk.size(x: A.Blk, y: A.Blk, h: A.Blk.after(x, y)) -> {A.Blk.size(x) == A.Blk.size(y) : Nat}:
  match x y h:
    case A.Blk{+t, +k, _, _} A.Blk{+u, +j, _, _} Tuple{Tuple{g, e}, _}:
      %e : {A.Block.size(A.Sh.r(t), Nt.Flat.size(k)) == A.Block.size(A.Sh.r(u), Nt.Flat.size(_)) : Nat}
      Equal.cong(A.Sh, Nat, i => A.Block.size(A.Sh.r(i), Nt.Flat.size(k)), t, u, g)

def blks.end(ds: List<&2, A.Blk>, xs: List<&2, A.Blk>, h: A.Blks.after(ds, xs)) -> {A.Dir.end(ds) == A.Dir.end(xs) : Nat}:
  match ds xs h:
    case Nil{} Nil{} _:
      {==}
    case Con{+x, +rest} Con{+y, +more} Tuple{g, r}:
      %blk.size(x, y, g) : {Nat.add(A.Blk.size(x), A.Dir.end(rest)) == Nat.add(_, A.Dir.end(more)) : Nat}
      %blks.end(rest, more, r) : {Nat.add(A.Blk.size(x), A.Dir.end(rest)) == Nat.add(A.Blk.size(x), _) : Nat}
      {==}
    case Nil{} Con{+y, +more} r:
      Empty.absurd({8n == A.Dir.end(Con{y, more}) : Nat}, r)
    case Con{+x, +rest} Nil{} r:
      Empty.absurd({A.Dir.end(Con{x, rest}) == 8n : Nat}, r)

# the block at b, later
def Later(+x: A.Blk, +b: Nat, +xs: List<&2, A.Blk>) -> Data:
  Hp.Ex(A.Blk, y => Sp.And(A.Dir.has(xs, b, y), A.Blk.after(x, y)))

def later.up(-x: A.Blk, -b: Nat, -y: A.Blk, -xs: List<&2, A.Blk>, h: Later(x, b, xs)) -> Later(x, b, Con{y, xs}):
  (+z, (has, af)) = h
  (z, (Inr{has}, af))

def blks.has(ds: List<&2, A.Blk>, xs: List<&2, A.Blk>, +b: Nat, +x: A.Blk, h: A.Blks.after(ds, xs), has: A.Dir.has(ds, b, x)) -> Later(x, b, xs):
  match ds xs h has:
    case Nil{} +xs0 _ e:
      Empty.absurd(Later(x, b, xs0), e)
    case Con{+x0, +rest} Con{+y, +more} Tuple{g, r} Inl{Tuple{e, same}}:
      +x1 = x0
      (y, (Inl{(Equal.trans(Nat, A.Dir.end(more), A.Dir.end(rest), b, Equal.sym(Nat, A.Dir.end(rest), A.Dir.end(more), blks.end(rest, more, r)), e), {==})}, (%same : A.Blk.after(_, y); g)))
    case Con{_, +rest} Con{+y, +more} Tuple{_, r} Inr{h2}:
      later.up(x, b, y, more, blks.has(rest, more, b, x, r, h2))
    case Con{_, _} Nil{} r _:
      Empty.absurd(Later(x, b, Nil{}), r)

def dir.has(+ds: List<&2, A.Blk>, xs: List<&2, A.Blk>, +b: Nat, +x: A.Blk, h: A.Dir.after(ds, xs), has: A.Dir.has(ds, b, x)) -> Later(x, b, xs):
  match xs h:
    case Nil{} h0:
      blks.has(ds, Nil{}, b, x, h0, has)
    case Con{+y, +rest} Inl{h0}:
      blks.has(ds, Con{y, rest}, b, x, h0, has)
    case Con{+y, +rest} Inr{h0}:
      later.up(x, b, y, rest, dir.has(ds, rest, b, x, h0, has))

def sees.of(-xs: List<&2, A.Blk>, +b: Nat, +x: A.Blk, +a: Nat, +t: A.Sh, +ea: List<&2, A.El>, l: Later(x, b, xs), sh: {A.Blk.sh(x) == t : A.Sh}, at: {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.El>>}) -> A.Dir.sees(xs, a, t, ea):
  (+y, (has, +af)) = l
  (b, (y, (has, (Equal.trans(A.Sh, A.Blk.sh(y), A.Blk.sh(x), t, Equal.sym(A.Sh, A.Blk.sh(x), A.Blk.sh(y), blk.sh(x, y, af)), sh), blk.sees(x, y, b, a, ea, af, at)))))

# LAW: a version that is there stays as it is
def dir.sees(+ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, +a: Nat, +t: A.Sh, +ea: List<&2, A.El>, h: A.Dir.after(ds, xs), s: A.Dir.sees(ds, a, t, ea)) -> A.Dir.sees(xs, a, t, ea):
  (+b, (+x, (has, (sh, at)))) = s
  sees.of(xs, b, x, a, t, ea, dir.has(ds, xs, b, x, h, has), sh, at)

# Growth of growth
# ----------------

def olds.trans(+es: List<&2, A.El>, +us: List<&2, A.Old>, +fs: List<&2, A.El>, +vs: List<&2, A.Old>, ws: List<&2, A.Old>, +gs: List<&2, A.El>, a: A.Olds.after(es, us, vs, fs), b: A.Olds.after(fs, vs, ws, gs)) -> A.Olds.after(es, us, ws, gs):
  match ws b:
    case Nil{} Tuple{e, g}:
      %e : A.Olds.after(es, us, Nil{}, _)
      (%g : A.Olds.after(es, us, _, fs); a)
    case Con{+w, +rest} Inl{Tuple{e, g}}:
      %e : A.Olds.after(es, us, Con{w, rest}, _)
      %g : A.Olds.after(es, us, _, fs)
      a
    case Con{+w, +rest} Inr{more}:
      Inr{olds.trans(es, us, fs, vs, rest, A.Els.undo(gs, w), a, more)}

def blk.trans(x: A.Blk, y: A.Blk, z: A.Blk, a: A.Blk.after(x, y), b: A.Blk.after(y, z)) -> A.Blk.after(x, z):
  match x y z a b:
    case A.Blk{+t, +k, +es, +us} A.Blk{+u, +j, +fs, +vs} A.Blk{+v, +i, +gs, +ws} Tuple{Tuple{e1, e}, a0} Tuple{Tuple{g1, g}, b0}:
      ((Equal.trans(A.Sh, t, u, v, e1, g1), Equal.trans(Nat, k, j, i, e, g)), olds.trans(es, us, fs, vs, ws, gs, a0, b0))

def blks.trans(ds: List<&2, A.Blk>, xs: List<&2, A.Blk>, zs: List<&2, A.Blk>, a: A.Blks.after(ds, xs), b: A.Blks.after(xs, zs)) -> A.Blks.after(ds, zs):
  match ds xs zs a b:
    case Nil{} Nil{} Nil{} _ _:
      Unit{}
    case Con{x, rest} Con{y, more} Con{z, last} Tuple{a0, a1} Tuple{b0, b1}:
      (blk.trans(x, y, z, a0, b0), blks.trans(rest, more, last, a1, b1))
    case Nil{} Con{_, _} +zs0 a0 _:
      Empty.absurd(A.Blks.after(Nil{}, zs0), a0)
    case Con{+x, +rest} Nil{} +zs0 a0 _:
      Empty.absurd(A.Blks.after(Con{x, rest}, zs0), a0)
    case Nil{} Nil{} Con{_, _} _ b0:
      Empty.absurd(Empty, b0)
    case Con{_, _} Con{_, _} Nil{} _ b0:
      Empty.absurd(Empty, b0)

def dir.blks(+ds: List<&2, A.Blk>, xs: List<&2, A.Blk>, zs: List<&2, A.Blk>, a: A.Dir.after(ds, xs), b: A.Blks.after(xs, zs)) -> A.Dir.after(ds, zs):
  match xs zs a b:
    case Nil{} Nil{} a0 _:
      a0
    case Con{+y, +more} Con{+z, +last} Inl{a0} +b0:
      Inl{blks.trans(ds, Con{y, more}, Con{z, last}, a0, b0)}
    case Con{_, +more} Con{_, +last} Inr{a0} Tuple{_, b0}:
      Inr{dir.blks(ds, more, last, a0, b0)}
    case Nil{} Con{+z, +last} _ b0:
      Empty.absurd(A.Dir.after(ds, Con{z, last}), b0)
    case Con{_, _} Nil{} _ b0:
      Empty.absurd(A.Dir.after(ds, Nil{}), b0)

def after.trans(+ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, zs: List<&2, A.Blk>, +a: A.Dir.after(ds, xs), b: A.Dir.after(xs, zs)) -> A.Dir.after(ds, zs):
  match zs b:
    case Nil{} b0:
      dir.blks(ds, xs, Nil{}, a, b0)
    case Con{+z, +rest} Inl{b0}:
      dir.blks(ds, xs, Con{z, rest}, a, b0)
    case Con{_, +rest} Inr{b0}:
      Inr{after.trans(ds, xs, rest, a, b0)}

# A new version
# -------------

def fine.push(+t: A.Sh, +k: Nat, +es: List<&2, A.El>, +us: List<&2, A.Old>, +b: Nat, +q: Nat, +eq: {2n+Nat.add(A.Sh.r(t), A.Olds.top(A.Sh.r(t), us, A.Block.first(A.Sh.r(t), Nt.Flat.size(k), b))) == q : Nat}, +m: Nat, +w: List<&2, Nt.Wd>, +j: Nat, +v: List<&2, Nt.Wd>,
  +sc: A.Row.is(A.Sh.r(t), v), +get: Al.Same(es, j, A.El{w, m}), +lt: Sp.Le(1n+A.Olds.len(us), Nt.Flat.size(k)), h: A.Blk.fine(A.Blk{t, k, es, us}, b)) -> A.Blk.fine(Au.Pushed(t, k, es, us, q, m, w, j, v), b):
  ((sh, (small, (len, _))), (marks, (+fe, fu))) = h
  +r = A.Sh.r(t)
  +p = A.Block.first(r, Nt.Flat.size(k), b)
  ((sh, (small, (Equal.trans(Nat, A.Els.len(A.Els.set(es, j, A.El{v, q})), A.Els.len(es), Nt.Flat.size(k), Ae.len.set(es, j, A.El{v, q}), len), lt))),
    (((v, (%Equal.sym(Nat, 2n+Nat.add(r, A.Olds.top(r, us, p)), q, eq) : Al.Same(A.Els.set(es, j, A.El{v, q}), j, A.El{v, _}); Ae.get.same(es, j, A.El{v, q}, A.El{w, m}, get))),
        (%Equal.sym(List<&2, A.El>, A.Els.set(A.Els.set(es, j, A.El{v, q}), j, A.El{w, m}), es, Ae.set.back(es, j, A.El{v, q}, A.El{w, m}, get)) : A.Marks(r, us, _, p); marks)),
      (Ae.fine.set(r, es, j, v, q, sc, fe), (Ae.fine.get(r, es, j, w, m, fe, get), fu))))

def after.push(+t: A.Sh, +k: Nat, +es: List<&2, A.El>, +us: List<&2, A.Old>, +q: Nat, +m: Nat, +w: List<&2, Nt.Wd>, +j: Nat, +v: List<&2, Nt.Wd>, +get: Al.Same(es, j, A.El{w, m})) -> A.Blk.after(A.Blk{t, k, es, us}, Au.Pushed(t, k, es, us, q, m, w, j, v)):
  (({==}, {==}), Inr{(%Equal.sym(List<&2, A.El>, A.Els.set(A.Els.set(es, j, A.El{v, q}), j, A.El{w, m}), es, Ae.set.back(es, j, A.El{v, q}, A.El{w, m}, get)) : A.Olds.after(es, us, us, _); olds.refl(es, us))})

# the memory ws2 has the blocks xs, which are ds but for the one at b, which is y
def Changed(+ds: List<&2, A.Blk>, +ws2: List<&2, Nt.Wd>, +b: Nat, +y: A.Blk) -> Data:
  Hp.Ex(List<&2, A.Blk>, xs => Sp.And(A.Dir.in(xs, ws2), Sp.And(A.Dir.has(xs, b, y), A.Blks.after(ds, xs))))

def changed.up(+x: A.Blk, +rest: List<&2, A.Blk>, +ws2: List<&2, Nt.Wd>, +b: Nat, +y: A.Blk, fine: A.Blk.fine(x, A.Dir.end(rest)), in: A.Blk.in(x, ws2, A.Dir.end(rest)), h: Changed(rest, ws2, b, y)) -> Changed(Con{x, rest}, ws2, b, y):
  (+xs, (d, (has, af0))) = h
  +af = {af0 : A.Blks.after(rest, xs)}
  +e = blks.end(rest, xs, af)
  (Con{x, xs}, (((%e : A.Blk.fine(x, _); fine), (%e : A.Blk.in(x, ws2, _); in)), d), (Inr{has}, (blk.refl(x), af)))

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

# LAW: writes in one block change this block only
def dir.push(ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +ps: List<&2, Am.Put>, +b: Nat, +x: A.Blk, +y: A.Blk, +af: A.Blk.after(x, y), +inside: Au.Inside(ps, b, Nat.add(A.Blk.size(x), b)), fine: A.Blk.fine(y, b), new: A.Blk.in(y, Am.Puts(ps, ws), b),
  in: A.Dir.in(ds, ws), has: A.Dir.has(ds, b, x)) -> Changed(ds, Am.Puts(ps, ws), b, y):
  match ds in has:
    case Nil{} _ h:
      Empty.absurd(Changed(Nil{}, Am.Puts(ps, ws), b, y), h)
    case Con{+x0, +rest} Tuple{_, more} Inl{Tuple{+e, g}}:
      (Con{y, rest}, ((((%Equal.sym(Nat, A.Dir.end(rest), b, e) : A.Blk.fine(y, _); fine), (%Equal.sym(Nat, A.Dir.end(rest), b, e) : A.Blk.in(y, Am.Puts(ps, ws), _); new)),
          Am.dir.out(rest, ps, ws, Au.out.below(ps, b, Nat.add(A.Blk.size(x), b), 8n, A.Dir.end(rest), L.le.eq(A.Dir.end(rest), b, e), inside), more)),
        (Inl{(e, {==})}, ((%Equal.sym(A.Blk, x0, x, g) : A.Blk.after(_, y); af), blks.refl(rest)))))
    case Con{+x0, +rest} Tuple{Tuple{+f0, i0}, more} Inr{+h}:
      +d = A.Dir.end(rest)
      changed.up(x0, rest, Am.Puts(ps, ws), b, y, f0, Am.blk.out(x0, ps, ws, d, f0, Au.out.above(ps, b, Nat.add(A.Blk.size(x), b), d, Nat.add(A.Blk.size(x0), d), has.low(rest, b, x, h), inside), i0),
        dir.push(rest, ws, ps, b, x, y, af, inside, fine, new, more, h))
