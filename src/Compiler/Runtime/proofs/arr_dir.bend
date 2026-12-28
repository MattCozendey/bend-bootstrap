# arrays: directories that grow
# =============================

import Base
import ../../../Shared/proofs/kit.bend as K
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

def olds.refl(+es: List<&2, A.Row()>, us: List<&2, A.Old>, +p: Nat) -> A.Olds.after(es, us, us, es, p):
  match us:
    case Nil{}:
      ({==}, {==})
    case Con{_, _}:
      Inl{({==}, {==})}

def ents.refl(vs: List<&2, A.Ent>) -> A.Ents.after(vs, vs):
  match vs:
    case Nil{}:
      {==}
    case Con{_, _}:
      Inl{{==}}

def blk.refl(x: A.Blk, +b: Nat) -> A.Blk.after(x, x, b):
  match x:
    case A.Blk{_, _, +es, +us}:
      (({==}, {==}), olds.refl(es, us, 2n+b))
    case A.Gap{_}:
      {==}
    case A.Log{_, +vs}:
      ({==}, ents.refl(vs))

def blks.refl(ds: List<&2, A.Blk>) -> A.Blks.after(ds, ds):
  match ds:
    case Nil{}:
      Unit{}
    case Con{x, +rest}:
      (blk.refl(x, A.Dir.end(rest)), blks.refl(rest))

# versions that are there stay
def sees.up(+v: A.Old, +rest: List<&2, A.Old>, +fs: List<&2, A.Row()>, +p: Nat, +a: Nat, +ea: List<&2, A.Row()>, new: A.Olds.fresh(A.Old.adr(v), rest, p), +at: {A.Vers.at(rest, A.Els.undo(fs, v), p, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}) -> {A.Vers.at(Con{v, rest}, fs, p, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}:
  %Equal.sym(Bool, Nat.is_eq(A.Old.adr(v), a), False{}, Ae.vers.fresh(rest, A.Els.undo(fs, v), p, a, ea, A.Old.adr(v), new, at)) : {A.Pick(_, fs, A.Vers.at(rest, A.Els.undo(fs, v), p, a)) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}
  at

def olds.sees(+es: List<&2, A.Row()>, +us: List<&2, A.Old>, vs: List<&2, A.Old>, +fs: List<&2, A.Row()>, +p: Nat, +a: Nat, +ea: List<&2, A.Row()>, h: A.Olds.after(es, us, vs, fs, p), +at: {A.Vers.at(us, es, p, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}) -> {A.Vers.at(vs, fs, p, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}:
  match vs h:
    case Nil{} Tuple{e, g}:
      %e : {A.Vers.at(Nil{}, _, p, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}
      %g : {A.Vers.at(_, es, p, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}
      at
    case Con{+v, +rest} Inl{Tuple{e, g}}:
      %e : {A.Vers.at(Con{v, rest}, _, p, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}
      %g : {A.Vers.at(_, es, p, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}
      at
    case Con{+v, +rest} Inr{Tuple{new, more}}:
      sees.up(v, rest, fs, p, a, ea, new, olds.sees(es, us, rest, A.Els.undo(fs, v), p, a, ea, more, at))

def blk.sees(x: A.Blk, y: A.Blk, +b: Nat, +a: Nat, +ea: List<&2, A.Row()>, h: A.Blk.after(x, y, b), at: {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}) -> {A.Blk.at(y, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}:
  match x y h:
    case A.Blk{_, _, +es, +us} A.Blk{_, _, +fs, +vs} Tuple{_, more}:
      olds.sees(es, us, vs, fs, 2n+b, a, ea, more, at)
    case A.Gap{_} +y0 _:
      K.none.some(List<&2, A.Row()>, {A.Blk.at(y0, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}, ea, at)
    case A.Log{_, _} +y0 _:
      K.none.some(List<&2, A.Row()>, {A.Blk.at(y0, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}, ea, at)
    case A.Blk{_, _, _, _} A.Gap{_} h0:
      Empty.absurd({None{} == Some{ea} : Maybe<&2, List<&2, A.Row()>>}, h0)
    case A.Blk{_, _, _, _} A.Log{_, _} h0:
      Empty.absurd({None{} == Some{ea} : Maybe<&2, List<&2, A.Row()>>}, h0)

def blk.sh(x: A.Blk, y: A.Blk, -b: Nat, h: A.Blk.after(x, y, b)) -> {A.Blk.sh(x) == A.Blk.sh(y) : A.Sh}:
  match x y h:
    case A.Blk{_, _, _, _} A.Blk{_, _, _, _} Tuple{Tuple{g, _}, _}:
      g
    case A.Gap{_} A.Gap{_} _:
      {==}
    case A.Log{_, _} A.Log{_, _} _:
      {==}
    case A.Gap{_} A.Log{_, _} _:
      {==}
    case A.Log{_, _} A.Gap{_} _:
      {==}
    case A.Blk{+t, _, _, _} A.Gap{_} e:
      Empty.absurd({t == A.Sh.one() : A.Sh}, e)
    case A.Gap{_} A.Blk{+t, _, _, _} e:
      Empty.absurd({A.Sh.one() == t : A.Sh}, e)
    case A.Blk{+t, _, _, _} A.Log{_, _} e:
      Empty.absurd({t == A.Sh.one() : A.Sh}, e)
    case A.Log{_, _} A.Blk{+t, _, _, _} e:
      Empty.absurd({A.Sh.one() == t : A.Sh}, e)

def blk.size(x: A.Blk, y: A.Blk, -b: Nat, h: A.Blk.after(x, y, b)) -> {A.Blk.size(x) == A.Blk.size(y) : Nat}:
  match x y h:
    case A.Blk{+t, +k, _, _} A.Blk{+u, +j, _, _} Tuple{Tuple{g, e}, _}:
      %e : {A.Block.size(A.Sh.r(t), Nt.Flat.size(k)) == A.Block.size(A.Sh.r(u), Nt.Flat.size(_)) : Nat}
      Equal.cong(A.Sh, Nat, i => A.Block.size(A.Sh.r(i), Nt.Flat.size(k)), t, u, g)
    case A.Gap{+n} A.Gap{+m} g:
      Equal.cong(Nat, Nat, i => 2n+i, n, m, g)
    case A.Log{+n, _} A.Log{+m, _} Tuple{g, _}:
      Equal.cong(Nat, Nat, i => 3n+i, n, m, g)
    case A.Blk{+t0, +k0, _, _} A.Gap{+n1} e:
      Empty.absurd({A.Block.size(A.Sh.r(t0), Nt.Flat.size(k0)) == 2n+n1 : Nat}, e)
    case A.Blk{+t0, +k0, _, _} A.Log{+m1, _} e:
      Empty.absurd({A.Block.size(A.Sh.r(t0), Nt.Flat.size(k0)) == 3n+m1 : Nat}, e)
    case A.Gap{+n0} A.Blk{+t1, +k1, _, _} e:
      Empty.absurd({2n+n0 == A.Block.size(A.Sh.r(t1), Nt.Flat.size(k1)) : Nat}, e)
    case A.Gap{+n0} A.Log{+m1, _} e:
      Empty.absurd({2n+n0 == 3n+m1 : Nat}, e)
    case A.Log{+m0, _} A.Blk{+t1, +k1, _, _} e:
      Empty.absurd({3n+m0 == A.Block.size(A.Sh.r(t1), Nt.Flat.size(k1)) : Nat}, e)
    case A.Log{+m0, _} A.Gap{+n1} e:
      Empty.absurd({3n+m0 == 2n+n1 : Nat}, e)

def blks.end(ds: List<&2, A.Blk>, xs: List<&2, A.Blk>, h: A.Blks.after(ds, xs)) -> {A.Dir.end(ds) == A.Dir.end(xs) : Nat}:
  match ds xs h:
    case Nil{} Nil{} _:
      {==}
    case Con{+x, +rest} Con{+y, +more} Tuple{g, r}:
      %blk.size(x, y, A.Dir.end(rest), g) : {Nat.add(A.Blk.size(x), A.Dir.end(rest)) == Nat.add(_, A.Dir.end(more)) : Nat}
      %blks.end(rest, more, r) : {Nat.add(A.Blk.size(x), A.Dir.end(rest)) == Nat.add(A.Blk.size(x), _) : Nat}
      {==}
    case Nil{} Con{+y, +more} r:
      Empty.absurd({8n == A.Dir.end(Con{y, more}) : Nat}, r)
    case Con{+x, +rest} Nil{} r:
      Empty.absurd({A.Dir.end(Con{x, rest}) == 8n : Nat}, r)

def later.up(-x: A.Blk, -b: Nat, -y: A.Blk, -xs: List<&2, A.Blk>, h: A.Later(x, b, xs)) -> A.Later(x, b, Con{y, xs}):
  (+z, (has, af)) = h
  (z, (Inr{has}, af))

def blks.has(ds: List<&2, A.Blk>, xs: List<&2, A.Blk>, +b: Nat, +x: A.Blk, h: A.Blks.after(ds, xs), has: A.Dir.has(ds, b, x)) -> A.Later(x, b, xs):
  match ds xs h has:
    case Nil{} +xs0 _ e:
      Empty.absurd(A.Later(x, b, xs0), e)
    case Con{+x0, +rest} Con{+y, +more} Tuple{g, r} Inl{Tuple{+e, same}}:
      +x1 = x0
      (y, (Inl{(Equal.trans(Nat, A.Dir.end(more), A.Dir.end(rest), b, Equal.sym(Nat, A.Dir.end(rest), A.Dir.end(more), blks.end(rest, more, r)), e), {==})}, (%same : A.Blk.after(_, y, b); (%e : A.Blk.after(x1, y, _); g))))
    case Con{_, +rest} Con{+y, +more} Tuple{_, r} Inr{h2}:
      later.up(x, b, y, more, blks.has(rest, more, b, x, r, h2))
    case Con{_, _} Nil{} r _:
      Empty.absurd(A.Later(x, b, Nil{}), r)

def gap.later(+xs: List<&2, A.Blk>, +b: Nat, +n: Nat, y: A.Blk, has: A.Dir.has(xs, b, y), h: A.Blk.after(A.Gap{n}, y, b)) -> A.Dir.has(xs, b, A.Gap{n}):
  match y:
    case A.Gap{+m}:
      %Equal.sym(Nat, n, m, h) : A.Dir.has(xs, b, A.Gap{_})
      has
    case A.Blk{_, _, _, _}:
      Empty.absurd(A.Dir.has(xs, b, A.Gap{n}), h)
    case A.Log{_, _}:
      Empty.absurd(A.Dir.has(xs, b, A.Gap{n}), h)

def later.gap(+xs: List<&2, A.Blk>, +b: Nat, +n: Nat, h: A.Later(A.Gap{n}, b, xs)) -> A.Dir.has(xs, b, A.Gap{n}):
  (+y, (g, af)) = h
  gap.later(xs, b, n, y, g, af)

# new versions keep the gaps
def blks.gap(+ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, +b: Nat, +n: Nat, h: A.Blks.after(ds, xs), has: A.Dir.has(ds, b, A.Gap{n})) -> A.Dir.has(xs, b, A.Gap{n}):
  later.gap(xs, b, n, blks.has(ds, xs, b, A.Gap{n}, h, has))

def after.up(ds: List<&2, A.Blk>, +y: A.Blk, +xs: List<&2, A.Blk>, h: A.Dir.after(ds, xs)) -> A.Dir.after(ds, Con{y, xs}):
  match ds h:
    case Nil{} _:
      Unit{}
    case Con{_, +rest} Tuple{Inl{g}, more}:
      (Inl{g}, after.up(rest, y, xs, more))
    case Con{+x, +rest} Tuple{Inr{l}, more}:
      (Inr{later.up(x, A.Dir.end(rest), y, xs, l)}, after.up(rest, y, xs, more))

# a new block
def after.new(+ds: List<&2, A.Blk>, +x: A.Blk, +xs: List<&2, A.Blk>, h: A.Dir.after(ds, xs)) -> A.Dir.after(ds, Con{x, xs}):
  after.up(ds, x, xs, h)

def after.blks(ds: List<&2, A.Blk>, xs: List<&2, A.Blk>, h: A.Blks.after(ds, xs)) -> A.Dir.after(ds, xs):
  match ds xs h:
    case Nil{} _ _:
      Unit{}
    case Con{+x, +rest} Con{+y, +more} Tuple{g, +r}:
      (Inr{(y, (Inl{(Equal.sym(Nat, A.Dir.end(rest), A.Dir.end(more), blks.end(rest, more, r)), {==})}, g))}, after.up(rest, y, more, after.blks(rest, more, r)))
    case Con{+x, +rest} Nil{} e:
      Empty.absurd(A.Dir.after(Con{x, rest}, Nil{}), e)

def after.refl(+ds: List<&2, A.Blk>) -> A.Dir.after(ds, ds):
  after.blks(ds, ds, blks.refl(ds))

def dir.has(ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, +b: Nat, +x: A.Blk, h: A.Dir.after(ds, xs), has: A.Dir.has(ds, b, x)) -> Sp.Alt({A.Blk.is_gap(x) == True{} : Bool}, A.Later(x, b, xs)):
  match ds h has:
    case Nil{} _ e:
      Empty.absurd(Sp.Alt({A.Blk.is_gap(x) == True{} : Bool}, A.Later(x, b, xs)), e)
    case Con{+y, +rest} Tuple{l, _} Inl{Tuple{e, g}}:
      %e : Sp.Alt({A.Blk.is_gap(x) == True{} : Bool}, A.Later(x, _, xs))
      (%g : Sp.Alt({A.Blk.is_gap(_) == True{} : Bool}, A.Later(_, A.Dir.end(rest), xs)); l)
    case Con{_, +rest} Tuple{_, more} Inr{h2}:
      dir.has(rest, xs, b, x, more, h2)

def sees.of(-xs: List<&2, A.Blk>, +b: Nat, +x: A.Blk, +a: Nat, +t: A.Sh, +ea: List<&2, A.Row()>, l: A.Later(x, b, xs), sh: {A.Blk.sh(x) == t : A.Sh}, at: {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}) -> A.Dir.sees(xs, a, t, ea):
  (+y, (has, +af)) = l
  (b, (y, (has, (Equal.trans(A.Sh, A.Blk.sh(y), A.Blk.sh(x), t, Equal.sym(A.Sh, A.Blk.sh(x), A.Blk.sh(y), blk.sh(x, y, b, af)), sh), blk.sees(x, y, b, a, ea, af, at)))))

def gap.sees(-G: Data, x: A.Blk, +b: Nat, +a: Nat, +ea: List<&2, A.Row()>, g: {A.Blk.is_gap(x) == True{} : Bool}, at: {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}) -> G:
  match x:
    case A.Blk{_, _, _, _}:
      K.ft(G, Equal.sym(Bool, False{}, True{}, g))
    case A.Gap{_}:
      K.none.some(List<&2, A.Row()>, G, ea, at)
    case A.Log{_, _}:
      K.none.some(List<&2, A.Row()>, G, ea, at)

def dir.sees.of(+xs: List<&2, A.Blk>, +b: Nat, +x: A.Blk, +a: Nat, +t: A.Sh, +ea: List<&2, A.Row()>, h: Sp.Alt({A.Blk.is_gap(x) == True{} : Bool}, A.Later(x, b, xs)), sh: {A.Blk.sh(x) == t : A.Sh}, at: {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}) -> A.Dir.sees(xs, a, t, ea):
  match h:
    case Inl{g}:
      gap.sees(A.Dir.sees(xs, a, t, ea), x, b, a, ea, g, at)
    case Inr{l}:
      sees.of(xs, b, x, a, t, ea, l, sh, at)

# LAW: a version that is there stays as it is
def dir.sees(+ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, +a: Nat, +t: A.Sh, +ea: List<&2, A.Row()>, h: A.Dir.after(ds, xs), s: A.Dir.sees(ds, a, t, ea)) -> A.Dir.sees(xs, a, t, ea):
  (+b, (+x, (has, (sh, at)))) = s
  dir.sees.of(xs, b, x, a, t, ea, dir.has(ds, xs, b, x, h, has), sh, at)

# Growth of growth
# ----------------

def olds.trans(+es: List<&2, A.Row()>, +us: List<&2, A.Old>, +fs: List<&2, A.Row()>, +vs: List<&2, A.Old>, ws: List<&2, A.Old>, +gs: List<&2, A.Row()>, +p: Nat, a: A.Olds.after(es, us, vs, fs, p), b: A.Olds.after(fs, vs, ws, gs, p)) -> A.Olds.after(es, us, ws, gs, p):
  match ws b:
    case Nil{} Tuple{e, g}:
      %e : A.Olds.after(es, us, Nil{}, _, p)
      (%g : A.Olds.after(es, us, _, fs, p); a)
    case Con{+w, +rest} Inl{Tuple{e, g}}:
      %e : A.Olds.after(es, us, Con{w, rest}, _, p)
      %g : A.Olds.after(es, us, _, fs, p)
      a
    case Con{+w, +rest} Inr{Tuple{new, more}}:
      Inr{(new, olds.trans(es, us, fs, vs, rest, A.Els.undo(gs, w), p, a, more))}

def ents.trans(+us: List<&2, A.Ent>, +vs: List<&2, A.Ent>, ws: List<&2, A.Ent>, a: A.Ents.after(us, vs), b: A.Ents.after(vs, ws)) -> A.Ents.after(us, ws):
  match ws b:
    case Nil{} g:
      %g : A.Ents.after(us, _)
      a
    case Con{+w, +rest} Inl{g}:
      %g : A.Ents.after(us, _)
      a
    case Con{+w, +rest} Inr{more}:
      Inr{ents.trans(us, vs, rest, a, more)}

def blk.trans(x: A.Blk, y: A.Blk, z: A.Blk, +b: Nat, a: A.Blk.after(x, y, b), h: A.Blk.after(y, z, b)) -> A.Blk.after(x, z, b):
  match x y z a h:
    case A.Blk{+t, +k, +es, +us} A.Blk{+u, +j, +fs, +vs} A.Blk{+v, +i, +gs, +ws} Tuple{Tuple{e1, e}, a0} Tuple{Tuple{g1, g}, b0}:
      ((Equal.trans(A.Sh, t, u, v, e1, g1), Equal.trans(Nat, k, j, i, e, g)), olds.trans(es, us, fs, vs, ws, gs, 2n+b, a0, b0))
    case A.Gap{+n} A.Gap{+m} A.Gap{+o} e g:
      Equal.trans(Nat, n, m, o, e, g)
    case A.Log{+n, +us} A.Log{+m, +vs} A.Log{+o, +ws} Tuple{e, a0} Tuple{g, b0}:
      (Equal.trans(Nat, n, m, o, e, g), ents.trans(us, vs, ws, a0, b0))
    case A.Blk{+t0, +k0, +e0, +u0} A.Gap{_} +z0 e _:
      Empty.absurd(A.Blk.after(A.Blk{t0, k0, e0, u0}, z0, b), e)
    case A.Blk{+t0, +k0, +e0, +u0} A.Log{_, _} +z0 e _:
      Empty.absurd(A.Blk.after(A.Blk{t0, k0, e0, u0}, z0, b), e)
    case A.Gap{+n0} A.Blk{_, _, _, _} +z0 e _:
      Empty.absurd(A.Blk.after(A.Gap{n0}, z0, b), e)
    case A.Gap{+n0} A.Log{_, _} +z0 e _:
      Empty.absurd(A.Blk.after(A.Gap{n0}, z0, b), e)
    case A.Log{+m0, +v0} A.Blk{_, _, _, _} +z0 e _:
      Empty.absurd(A.Blk.after(A.Log{m0, v0}, z0, b), e)
    case A.Log{+m0, +v0} A.Gap{_} +z0 e _:
      Empty.absurd(A.Blk.after(A.Log{m0, v0}, z0, b), e)
    case A.Blk{+t0, +k0, +e0, +u0} A.Blk{_, _, _, _} A.Gap{+n1} _ e:
      Empty.absurd(A.Blk.after(A.Blk{t0, k0, e0, u0}, A.Gap{n1}, b), e)
    case A.Blk{+t0, +k0, +e0, +u0} A.Blk{_, _, _, _} A.Log{+m1, +v1} _ e:
      Empty.absurd(A.Blk.after(A.Blk{t0, k0, e0, u0}, A.Log{m1, v1}, b), e)
    case A.Gap{+n0} A.Gap{_} A.Blk{+t1, +k1, +e1, +u1} _ e:
      Empty.absurd(A.Blk.after(A.Gap{n0}, A.Blk{t1, k1, e1, u1}, b), e)
    case A.Gap{+n0} A.Gap{_} A.Log{+m1, +v1} _ e:
      Empty.absurd(A.Blk.after(A.Gap{n0}, A.Log{m1, v1}, b), e)
    case A.Log{+m0, +v0} A.Log{_, _} A.Blk{+t1, +k1, +e1, +u1} _ e:
      Empty.absurd(A.Blk.after(A.Log{m0, v0}, A.Blk{t1, k1, e1, u1}, b), e)
    case A.Log{+m0, +v0} A.Log{_, _} A.Gap{+n1} _ e:
      Empty.absurd(A.Blk.after(A.Log{m0, v0}, A.Gap{n1}, b), e)

def gap.after(x: A.Blk, y: A.Blk, -b: Nat, g: {A.Blk.is_gap(y) == True{} : Bool}, h: A.Blk.after(x, y, b)) -> {A.Blk.is_gap(x) == True{} : Bool}:
  match x y:
    case A.Gap{_} _:
      {==}
    case A.Blk{_, _, _, _} A.Blk{_, _, _, _}:
      g
    case A.Log{_, _} A.Log{_, _}:
      g
    case A.Blk{_, _, _, _} A.Gap{_}:
      Empty.absurd({False{} == True{} : Bool}, h)
    case A.Blk{_, _, _, _} A.Log{_, _}:
      Empty.absurd({False{} == True{} : Bool}, h)
    case A.Log{_, _} A.Blk{_, _, _, _}:
      Empty.absurd({False{} == True{} : Bool}, h)
    case A.Log{_, _} A.Gap{_}:
      Empty.absurd({False{} == True{} : Bool}, h)

def later.trans(+x: A.Blk, +y: A.Blk, +b: Nat, +zs: List<&2, A.Blk>, +af: A.Blk.after(x, y, b), h: Sp.Alt({A.Blk.is_gap(y) == True{} : Bool}, A.Later(y, b, zs))) -> Sp.Alt({A.Blk.is_gap(x) == True{} : Bool}, A.Later(x, b, zs)):
  match h:
    case Inl{g}:
      Inl{gap.after(x, y, b, g, af)}
    case Inr{l}:
      (+z, (has, af2)) = l
      Inr{(z, (has, blk.trans(x, y, z, b, af, af2)))}

def after.trans(ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, +zs: List<&2, A.Blk>, a: A.Dir.after(ds, xs), +b: A.Dir.after(xs, zs)) -> A.Dir.after(ds, zs):
  match ds a:
    case Nil{} _:
      Unit{}
    case Con{_, +rest} Tuple{Inl{g}, more}:
      (Inl{g}, after.trans(rest, xs, zs, more, b))
    case Con{+x, +rest} Tuple{Inr{l}, more}:
      (+y, (has, af)) = l
      (later.trans(x, y, A.Dir.end(rest), zs, af, dir.has(xs, zs, A.Dir.end(rest), y, b, has)), after.trans(rest, xs, zs, more, b))

# The log
# -------

def ents.up(us: List<&2, A.Ent>, +vs: List<&2, A.Ent>, +b: Nat, +a: Nat, +e: A.Ent, h: A.Ents.after(vs, us), has: A.Ents.has(vs, b, a, e)) -> A.Ents.has(us, b, a, e):
  match us h:
    case Nil{} g:
      %g : A.Ents.has(_, b, a, e)
      has
    case Con{_, _} Inl{g}:
      %g : A.Ents.has(_, b, a, e)
      has
    case Con{_, +rest} Inr{more}:
      Inr{ents.up(rest, vs, b, a, e, more, has)}

def later.logs(+xs: List<&2, A.Blk>, +c: Nat, +n: Nat, +vs: List<&2, A.Ent>, +a: Nat, +e: A.Ent, y: A.Blk, has: A.Dir.has(xs, c, y), af: A.Blk.after(A.Log{n, vs}, y, c), h: A.Ents.has(vs, c, a, e)) -> A.Dir.logs(xs, a, e):
  match y af:
    case A.Log{+m, +us} Tuple{_, more}:
      (c, (m, (us, (has, ents.up(us, vs, c, a, e, more, h)))))
    case A.Gap{_} g:
      Empty.absurd(A.Dir.logs(xs, a, e), g)
    case A.Blk{_, _, _, _} g:
      Empty.absurd(A.Dir.logs(xs, a, e), g)

def logs.of(+xs: List<&2, A.Blk>, +c: Nat, +n: Nat, +vs: List<&2, A.Ent>, +a: Nat, +e: A.Ent, l: Sp.Alt({False{} == True{} : Bool}, A.Later(A.Log{n, vs}, c, xs)), h: A.Ents.has(vs, c, a, e)) -> A.Dir.logs(xs, a, e):
  match l:
    case Inl{g}:
      K.ft(A.Dir.logs(xs, a, e), Equal.sym(Bool, False{}, True{}, g))
    case Inr{g}:
      (+y, (has, af)) = g
      later.logs(xs, c, n, vs, a, e, y, has, af, h)

# a version of the log stays
def logs.up(+ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, +a: Nat, +e: A.Ent, af: A.Dir.after(ds, xs), h: A.Dir.logs(ds, a, e)) -> A.Dir.logs(xs, a, e):
  (+c, (+n, (+vs, (has, g)))) = h
  logs.of(xs, c, n, vs, a, e, dir.has(ds, xs, c, A.Log{n, vs}, af, has), g)

def olds.up(+t: A.Sh, us: List<&2, A.Old>, +b: Nat, +ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, +af: A.Dir.after(ds, xs), h: A.Olds.linked(t, us, b, ds)) -> A.Olds.linked(t, us, b, xs):
  match us h:
    case Nil{} _:
      Unit{}
    case Con{A.Old{+a, +j, +w}, +rest} Tuple{l, more}:
      (logs.up(ds, xs, a, A.Ent{t, b, A.Olds.top(rest, 2n+b), j, w}, af, l), olds.up(t, rest, b, ds, xs, af, more))

def blk.up(x: A.Blk, +b: Nat, +ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, +af: A.Dir.after(ds, xs), h: A.Blk.linked(x, b, ds)) -> A.Blk.linked(x, b, xs):
  match x:
    case A.Blk{+t, _, _, +us}:
      olds.up(t, us, b, ds, xs, af, h)
    case A.Gap{_}:
      Unit{}
    case A.Log{_, _}:
      Unit{}

def linked.up(zs: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, +af: A.Dir.after(ds, xs), h: A.Dir.linked(zs, ds)) -> A.Dir.linked(zs, xs):
  match zs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{l, more}:
      (blk.up(x, A.Dir.end(rest), ds, xs, af, l), linked.up(rest, ds, xs, af, more))

def chunk.later(+xs: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +c: Nat, +n: Nat, +vs: List<&2, A.Ent>, i: A.Is(ws, 5n, Nt.Wd.num{c}), y: A.Blk, has: A.Dir.has(xs, c, y), af: A.Blk.after(A.Log{n, vs}, y, c)) -> A.Chunk.at(xs, ws):
  match y af:
    case A.Log{+m, +us} _:
      Inr{(c, (m, (us, (has, i))))}
    case A.Gap{_} g:
      Empty.absurd(A.Chunk.at(xs, ws), g)
    case A.Blk{_, _, _, _} g:
      Empty.absurd(A.Chunk.at(xs, ws), g)

def chunk.of(+xs: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +c: Nat, +n: Nat, +vs: List<&2, A.Ent>, i: A.Is(ws, 5n, Nt.Wd.num{c}), l: Sp.Alt({False{} == True{} : Bool}, A.Later(A.Log{n, vs}, c, xs))) -> A.Chunk.at(xs, ws):
  match l:
    case Inl{g}:
      K.ft(A.Chunk.at(xs, ws), Equal.sym(Bool, False{}, True{}, g))
    case Inr{g}:
      (+y, (has, af)) = g
      chunk.later(xs, ws, c, n, vs, i, y, has, af)

# the chunk of the word 5 stays
def chunk.up(+ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, af: A.Dir.after(ds, xs), h: A.Chunk.at(ds, ws)) -> A.Chunk.at(xs, ws):
  match h:
    case Inl{i}:
      Inl{i}
    case Inr{g}:
      (+c, (+n, (+vs, (has, i)))) = g
      chunk.of(xs, ws, c, n, vs, i, dir.has(ds, xs, c, A.Log{n, vs}, af, has))

# Blocks that stay
# ----------------

# the blocks of ds are in xs as they are, but for the gaps
def Stay(ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{+x, +rest}:
      Sp.And(Sp.Alt({A.Blk.is_gap(x) == True{} : Bool}, A.Dir.has(xs, A.Dir.end(rest), x)), Stay(rest, xs))

def stay.up(ds: List<&2, A.Blk>, +y: A.Blk, +xs: List<&2, A.Blk>, h: Stay(ds, xs)) -> Stay(ds, Con{y, xs}):
  match ds h:
    case Nil{} _:
      Unit{}
    case Con{_, +rest} Tuple{Inl{g}, more}:
      (Inl{g}, stay.up(rest, y, xs, more))
    case Con{_, +rest} Tuple{Inr{l}, more}:
      (Inr{Inr{l}}, stay.up(rest, y, xs, more))

def stay.refl(ds: List<&2, A.Blk>) -> Stay(ds, ds):
  match ds:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (Inr{Inl{({==}, {==})}}, stay.up(rest, x, rest, stay.refl(rest)))

def stay.after(ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, h: Stay(ds, xs)) -> A.Dir.after(ds, xs):
  match ds h:
    case Nil{} _:
      Unit{}
    case Con{_, +rest} Tuple{Inl{g}, more}:
      (Inl{g}, stay.after(rest, xs, more))
    case Con{+x, +rest} Tuple{Inr{l}, more}:
      (Inr{(x, (l, blk.refl(x, A.Dir.end(rest))))}, stay.after(rest, xs, more))

def stay.has(ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, +b: Nat, +x: A.Blk, no: {A.Blk.is_gap(x) == False{} : Bool}, h: Stay(ds, xs), has: A.Dir.has(ds, b, x)) -> A.Dir.has(xs, b, x):
  match ds h has:
    case Nil{} _ e:
      Empty.absurd(A.Dir.has(xs, b, x), e)
    case Con{+y, +rest} Tuple{Inl{g}, _} Inl{Tuple{_, e}}:
      K.ff(A.Dir.has(xs, b, x), Equal.trans(Bool, False{}, A.Blk.is_gap(x), True{}, Equal.sym(Bool, A.Blk.is_gap(x), False{}, no), (%e : {A.Blk.is_gap(_) == True{} : Bool}; g)))
    case Con{+y, +rest} Tuple{Inr{l}, _} Inl{Tuple{e1, e}}:
      %e1 : A.Dir.has(xs, _, x)
      %e : A.Dir.has(xs, A.Dir.end(rest), _)
      l
    case Con{_, +rest} Tuple{_, more} Inr{g}:
      stay.has(rest, xs, b, x, no, more, g)

# Blocks lie apart
# ----------------

# LAW: two blocks are the same one, or no word is in both
def apart(ds: List<&2, A.Blk>, +c: Nat, +x: A.Blk, +d: Nat, +y: A.Blk, h: A.Dir.has(ds, c, x), g: A.Dir.has(ds, d, y)) -> Sp.Alt(Sp.And({c == d : Nat}, {x == y : A.Blk}), Sp.Alt(Sp.Le(Nat.add(A.Blk.size(x), c), d), Sp.Le(Nat.add(A.Blk.size(y), d), c))):
  match ds h g:
    case Nil{} e _:
      Empty.absurd(Sp.Alt(Sp.And({c == d : Nat}, {x == y : A.Blk}), Sp.Alt(Sp.Le(Nat.add(A.Blk.size(x), c), d), Sp.Le(Nat.add(A.Blk.size(y), d), c))), e)
    case Con{+z, +rest} Inl{Tuple{e1, g1}} Inl{Tuple{e2, g2}}:
      Inl{(Equal.trans(Nat, c, A.Dir.end(rest), d, Equal.sym(Nat, A.Dir.end(rest), c, e1), e2), Equal.trans(A.Blk, x, z, y, Equal.sym(A.Blk, z, x, g1), g2))}
    case Con{+z, +rest} Inl{Tuple{e1, _}} Inr{g2}:
      Inr{Inr{(%e1 : Sp.Le(Nat.add(A.Blk.size(y), d), _); Al.has.low(rest, d, y, g2))}}
    case Con{+z, +rest} Inr{h2} Inl{Tuple{e2, _}}:
      Inr{Inl{(%e2 : Sp.Le(Nat.add(A.Blk.size(x), c), _); Al.has.low(rest, c, x, h2))}}
    case Con{+z, +rest} Inr{h2} Inr{g2}:
      apart(rest, c, x, d, y, h2, g2)

# One block changes
# -----------------

# xs is ds with y in place of the block x at b
def Swap(ds: List<&2, A.Blk>, xs: List<&2, A.Blk>, +b: Nat, +x: A.Blk, +y: A.Blk) -> Data:
  match ds xs:
    case Con{+x0, +rest} Con{+y0, +more}:
      Sp.Alt(Sp.And({rest == more : List<&2, A.Blk>}, Sp.And({A.Dir.end(rest) == b : Nat}, Sp.And({x0 == x : A.Blk}, {y0 == y : A.Blk}))), Sp.And({x0 == y0 : A.Blk}, Swap(rest, more, b, x, y)))
    case _ _:
      Empty

def swap.has(ds: List<&2, A.Blk>, xs: List<&2, A.Blk>, +b: Nat, +x: A.Blk, +y: A.Blk, h: Swap(ds, xs, b, x, y)) -> A.Dir.has(xs, b, y):
  match ds xs h:
    case Nil{} +xs0 e:
      Empty.absurd(A.Dir.has(xs0, b, y), e)
    case Con{_, _} Nil{} e:
      Empty.absurd(Empty, e)
    case Con{_, +rest} Con{_, +more} Inl{Tuple{e, Tuple{g, Tuple{_, i}}}}:
      Inl{((%e : {A.Dir.end(_) == b : Nat}; g), i)}
    case Con{_, +rest} Con{_, +more} Inr{Tuple{_, more2}}:
      Inr{swap.has(rest, more, b, x, y, more2)}

def swap.blks(ds: List<&2, A.Blk>, xs: List<&2, A.Blk>, +b: Nat, +x: A.Blk, +y: A.Blk, +af: A.Blk.after(x, y, b), h: Swap(ds, xs, b, x, y)) -> A.Blks.after(ds, xs):
  match ds xs h:
    case Nil{} Nil{} _:
      Unit{}
    case Nil{} Con{_, _} e:
      e
    case Con{_, _} Nil{} e:
      e
    case Con{+x0, +rest} Con{+y0, +more} Inl{Tuple{e, Tuple{g, Tuple{i, j}}}}:
      ((%Equal.sym(Nat, A.Dir.end(rest), b, g) : A.Blk.after(x0, y0, _); %Equal.sym(A.Blk, x0, x, i) : A.Blk.after(_, y0, b); %Equal.sym(A.Blk, y0, y, j) : A.Blk.after(x, _, b); af), (%e : A.Blks.after(rest, _); blks.refl(rest)))
    case Con{+x0, +rest} Con{+y0, +more} Inr{Tuple{e, more2}}:
      ((%e : A.Blk.after(x0, _, A.Dir.end(rest)); blk.refl(x0, A.Dir.end(rest))), swap.blks(rest, more, b, x, y, af, more2))

def swap.end(ds: List<&2, A.Blk>, xs: List<&2, A.Blk>, +b: Nat, +x: A.Blk, +y: A.Blk, +sz: {A.Blk.size(x) == A.Blk.size(y) : Nat}, h: Swap(ds, xs, b, x, y)) -> {A.Dir.end(ds) == A.Dir.end(xs) : Nat}:
  match ds xs h:
    case Nil{} +xs0 e:
      Empty.absurd({8n == A.Dir.end(xs0) : Nat}, e)
    case Con{+x0, +rest} Nil{} e:
      Empty.absurd({A.Dir.end(Con{x0, rest}) == 8n : Nat}, e)
    case Con{+x0, +rest} Con{+y0, +more} Inl{Tuple{e, Tuple{_, Tuple{i, j}}}}:
      %e : {Nat.add(A.Blk.size(x0), A.Dir.end(rest)) == Nat.add(A.Blk.size(y0), A.Dir.end(_)) : Nat}
      %Equal.sym(A.Blk, x0, x, i) : {Nat.add(A.Blk.size(_), A.Dir.end(rest)) == Nat.add(A.Blk.size(y0), A.Dir.end(rest)) : Nat}
      %Equal.sym(A.Blk, y0, y, j) : {Nat.add(A.Blk.size(x), A.Dir.end(rest)) == Nat.add(A.Blk.size(_), A.Dir.end(rest)) : Nat}
      %sz : {Nat.add(A.Blk.size(x), A.Dir.end(rest)) == Nat.add(_, A.Dir.end(rest)) : Nat}
      {==}
    case Con{+x0, +rest} Con{+y0, +more} Inr{Tuple{e, more2}}:
      %e : {Nat.add(A.Blk.size(x0), A.Dir.end(rest)) == Nat.add(A.Blk.size(_), A.Dir.end(more)) : Nat}
      %swap.end(rest, more, b, x, y, sz, more2) : {Nat.add(A.Blk.size(x0), A.Dir.end(rest)) == Nat.add(A.Blk.size(x0), _) : Nat}
      {==}

def swap.linked(ds: List<&2, A.Blk>, xs: List<&2, A.Blk>, +b: Nat, +x: A.Blk, +y: A.Blk, +zs: List<&2, A.Blk>, +sz: {A.Blk.size(x) == A.Blk.size(y) : Nat}, +new: A.Blk.linked(y, b, zs), h: Swap(ds, xs, b, x, y), l: A.Dir.linked(ds, zs)) -> A.Dir.linked(xs, zs):
  match ds xs h l:
    case Nil{} +xs0 e _:
      Empty.absurd(A.Dir.linked(xs0, zs), e)
    case Con{_, _} Nil{} _ _:
      Unit{}
    case Con{+x0, +rest} Con{+y0, +more} Inl{Tuple{e0, Tuple{g, Tuple{_, j}}}} Tuple{_, m}:
      +e = {e0 : {rest == more : List<&2, A.Blk>}}
      ((%e : A.Blk.linked(y0, A.Dir.end(_), zs); %Equal.sym(Nat, A.Dir.end(rest), b, g) : A.Blk.linked(y0, _, zs); %Equal.sym(A.Blk, y0, y, j) : A.Blk.linked(_, b, zs); new), (%e : A.Dir.linked(_, zs); m))
    case Con{+x0, +rest} Con{+y0, +more} Inr{Tuple{e, w0}} Tuple{k, m}:
      +more2 = {w0 : Swap(rest, more, b, x, y)}
      ((%swap.end(rest, more, b, x, y, sz, more2) : A.Blk.linked(y0, _, zs); %e : A.Blk.linked(_, A.Dir.end(rest), zs); k), swap.linked(rest, more, b, x, y, zs, sz, new, more2, m))

def swap.vers(ds: List<&2, A.Blk>, xs: List<&2, A.Blk>, +b: Nat, +x: A.Blk, +y: A.Blk, h: Swap(ds, xs, b, x, y)) -> {Nat.add(A.Blk.vers(x), A.Dir.vers(xs)) == Nat.add(A.Blk.vers(y), A.Dir.vers(ds)) : Nat}:
  match ds xs h:
    case Nil{} +xs0 e:
      Empty.absurd({Nat.add(A.Blk.vers(x), A.Dir.vers(xs0)) == Nat.add(A.Blk.vers(y), 0n) : Nat}, e)
    case Con{+x0, +rest} Nil{} e:
      Empty.absurd({Nat.add(A.Blk.vers(x), 0n) == Nat.add(A.Blk.vers(y), A.Dir.vers(Con{x0, rest})) : Nat}, e)
    case Con{+x0, +rest} Con{+y0, +more} Inl{Tuple{e, Tuple{_, Tuple{i, j}}}}:
      %e : {Nat.add(A.Blk.vers(x), Nat.add(A.Blk.vers(y0), A.Dir.vers(_))) == Nat.add(A.Blk.vers(y), Nat.add(A.Blk.vers(x0), A.Dir.vers(rest))) : Nat}
      %Equal.sym(A.Blk, x0, x, i) : {Nat.add(A.Blk.vers(x), Nat.add(A.Blk.vers(y0), A.Dir.vers(rest))) == Nat.add(A.Blk.vers(y), Nat.add(A.Blk.vers(_), A.Dir.vers(rest))) : Nat}
      %Equal.sym(A.Blk, y0, y, j) : {Nat.add(A.Blk.vers(x), Nat.add(A.Blk.vers(_), A.Dir.vers(rest))) == Nat.add(A.Blk.vers(y), Nat.add(A.Blk.vers(x), A.Dir.vers(rest))) : Nat}
      L.ring([A.Blk.vers(x), A.Blk.vers(y), A.Dir.vers(rest)], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.V{1n}, L.P{L.V{0n}, L.V{2n}}}, {==}, {==})
    case Con{+x0, +rest} Con{+y0, +more} Inr{Tuple{e, more2}}:
      +z = A.Blk.vers(x0)
      %e : {Nat.add(A.Blk.vers(x), Nat.add(A.Blk.vers(_), A.Dir.vers(more))) == Nat.add(A.Blk.vers(y), Nat.add(z, A.Dir.vers(rest))) : Nat}
      %L.ring([A.Blk.vers(x), z, A.Dir.vers(more)], L.P{L.V{1n}, L.P{L.V{0n}, L.V{2n}}}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, {==}, {==}) : {_ == Nat.add(A.Blk.vers(y), Nat.add(z, A.Dir.vers(rest))) : Nat}
      %L.ring([A.Blk.vers(y), z, A.Dir.vers(rest)], L.P{L.V{1n}, L.P{L.V{0n}, L.V{2n}}}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, {==}, {==}) : {Nat.add(z, Nat.add(A.Blk.vers(x), A.Dir.vers(more))) == _ : Nat}
      %swap.vers(rest, more, b, x, y, more2) : {Nat.add(z, Nat.add(A.Blk.vers(x), A.Dir.vers(more))) == Nat.add(z, _) : Nat}
      {==}

def swap.ents(ds: List<&2, A.Blk>, xs: List<&2, A.Blk>, +b: Nat, +x: A.Blk, +y: A.Blk, h: Swap(ds, xs, b, x, y)) -> {Nat.add(A.Blk.logs(x), A.Dir.ents(xs)) == Nat.add(A.Blk.logs(y), A.Dir.ents(ds)) : Nat}:
  match ds xs h:
    case Nil{} +xs0 e:
      Empty.absurd({Nat.add(A.Blk.logs(x), A.Dir.ents(xs0)) == Nat.add(A.Blk.logs(y), 0n) : Nat}, e)
    case Con{+x0, +rest} Nil{} e:
      Empty.absurd({Nat.add(A.Blk.logs(x), 0n) == Nat.add(A.Blk.logs(y), A.Dir.ents(Con{x0, rest})) : Nat}, e)
    case Con{+x0, +rest} Con{+y0, +more} Inl{Tuple{e, Tuple{_, Tuple{i, j}}}}:
      %e : {Nat.add(A.Blk.logs(x), Nat.add(A.Blk.logs(y0), A.Dir.ents(_))) == Nat.add(A.Blk.logs(y), Nat.add(A.Blk.logs(x0), A.Dir.ents(rest))) : Nat}
      %Equal.sym(A.Blk, x0, x, i) : {Nat.add(A.Blk.logs(x), Nat.add(A.Blk.logs(y0), A.Dir.ents(rest))) == Nat.add(A.Blk.logs(y), Nat.add(A.Blk.logs(_), A.Dir.ents(rest))) : Nat}
      %Equal.sym(A.Blk, y0, y, j) : {Nat.add(A.Blk.logs(x), Nat.add(A.Blk.logs(_), A.Dir.ents(rest))) == Nat.add(A.Blk.logs(y), Nat.add(A.Blk.logs(x), A.Dir.ents(rest))) : Nat}
      L.ring([A.Blk.logs(x), A.Blk.logs(y), A.Dir.ents(rest)], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.V{1n}, L.P{L.V{0n}, L.V{2n}}}, {==}, {==})
    case Con{+x0, +rest} Con{+y0, +more} Inr{Tuple{e, more2}}:
      +z = A.Blk.logs(x0)
      %e : {Nat.add(A.Blk.logs(x), Nat.add(A.Blk.logs(_), A.Dir.ents(more))) == Nat.add(A.Blk.logs(y), Nat.add(z, A.Dir.ents(rest))) : Nat}
      %L.ring([A.Blk.logs(x), z, A.Dir.ents(more)], L.P{L.V{1n}, L.P{L.V{0n}, L.V{2n}}}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, {==}, {==}) : {_ == Nat.add(A.Blk.logs(y), Nat.add(z, A.Dir.ents(rest))) : Nat}
      %L.ring([A.Blk.logs(y), z, A.Dir.ents(rest)], L.P{L.V{1n}, L.P{L.V{0n}, L.V{2n}}}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, {==}, {==}) : {Nat.add(z, Nat.add(A.Blk.logs(x), A.Dir.ents(more))) == _ : Nat}
      %swap.ents(rest, more, b, x, y, more2) : {Nat.add(z, Nat.add(A.Blk.logs(x), A.Dir.ents(more))) == Nat.add(z, _) : Nat}
      {==}

# the memory ws2 has the blocks xs, which are ds but for the one at b: it was x, and is y
def Changed(+ds: List<&2, A.Blk>, +ws2: List<&2, Nt.Wd>, +b: Nat, +x: A.Blk, +y: A.Blk) -> Data:
  Hp.Ex(List<&2, A.Blk>, xs => Sp.And(A.Dir.in(xs, ws2), Swap(ds, xs, b, x, y)))

def changed.up(+x0: A.Blk, +rest: List<&2, A.Blk>, +ws2: List<&2, Nt.Wd>, +b: Nat, +x: A.Blk, +y: A.Blk, +sz: {A.Blk.size(x) == A.Blk.size(y) : Nat}, fine: A.Blk.fine(x0, A.Dir.end(rest)), in: A.Blk.in(x0, ws2, A.Dir.end(rest)), h: Changed(rest, ws2, b, x, y)) -> Changed(Con{x0, rest}, ws2, b, x, y):
  (+xs, (d, +sw)) = h
  +e = {swap.end(rest, xs, b, x, y, sz, sw) : {A.Dir.end(rest) == A.Dir.end(xs) : Nat}}
  (Con{x0, xs}, (((%e : A.Blk.fine(x0, _); fine), (%e : A.Blk.in(x0, ws2, _); in)), d), Inr{({==}, sw)})

# LAW: writes in one block change this block only
def dir.push(ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +ps: List<&2, Am.Put>, +b: Nat, +x: A.Blk, +y: A.Blk, +sz: {A.Blk.size(x) == A.Blk.size(y) : Nat}, +inside: Au.Inside(ps, b, Nat.add(A.Blk.size(x), b)), fine: A.Blk.fine(y, b), new: A.Blk.in(y, Am.Puts(ps, ws), b),
  in: A.Dir.in(ds, ws), has: A.Dir.has(ds, b, x)) -> Changed(ds, Am.Puts(ps, ws), b, x, y):
  match ds in has:
    case Nil{} _ h:
      Empty.absurd(Changed(Nil{}, Am.Puts(ps, ws), b, x, y), h)
    case Con{+x0, +rest} Tuple{_, more} Inl{Tuple{+e, g}}:
      (Con{y, rest}, ((((%Equal.sym(Nat, A.Dir.end(rest), b, e) : A.Blk.fine(y, _); fine), (%Equal.sym(Nat, A.Dir.end(rest), b, e) : A.Blk.in(y, Am.Puts(ps, ws), _); new)),
          Am.dir.out(rest, ps, ws, Au.out.below(ps, b, Nat.add(A.Blk.size(x), b), 8n, A.Dir.end(rest), L.le.eq(A.Dir.end(rest), b, e), inside), more)),
        Inl{({==}, (e, (g, {==})))}))
    case Con{+x0, +rest} Tuple{Tuple{+f0, i0}, more} Inr{+h}:
      +d = A.Dir.end(rest)
      changed.up(x0, rest, Am.Puts(ps, ws), b, x, y, sz, f0, Am.blk.out(x0, ps, ws, d, f0, Au.out.above(ps, b, Nat.add(A.Blk.size(x), b), d, Nat.add(A.Blk.size(x0), d), Al.has.low(rest, b, x, h), inside), i0),
        dir.push(rest, ws, ps, b, x, y, sz, inside, fine, new, more, h))

# A new version
# -------------

def fine.push(+t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, -b: Nat, +q: Nat, +j: Nat, +w: A.Row(), +v: A.Row(), +rv: A.Row.is(A.Sh.r(t), v), +get: {A.Els.get(es, j) == Some{w} : Maybe<&2, A.Row()>}, h: A.Blk.fine(A.Blk{t, k, es, us}, b)) -> A.Blk.fine(Au.Pushed(t, k, es, us, q, j, w, v), b):
  ((sh, (small, len)), (+fe, fu)) = h
  +r = A.Sh.r(t)
  ((sh, (small, Equal.trans(Nat, A.Els.len(A.Els.set(es, j, v)), A.Els.len(es), Nt.Flat.size(k), Ae.len.set(es, j, v), len))), (Ae.fine.set(r, es, j, v, rv, fe), (Ae.fine.get(r, es, j, w, fe, get), fu)))

def after.push(+t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +q: Nat, +j: Nat, +w: A.Row(), +v: A.Row(), +b: Nat, +get: {A.Els.get(es, j) == Some{w} : Maybe<&2, A.Row()>}, new: A.Olds.fresh(q, us, 2n+b)) -> A.Blk.after(A.Blk{t, k, es, us}, Au.Pushed(t, k, es, us, q, j, w, v), b):
  (({==}, {==}), Inr{(new, (%Equal.sym(List<&2, A.Row()>, A.Els.set(A.Els.set(es, j, v), j, w), es, Ae.set.back(es, j, v, w, get)) : A.Olds.after(es, us, us, _, 2n+b); olds.refl(es, us, 2n+b)))})

# a version is not at the free room of a chunk
def fresh.apart(+n: Nat, +c: Nat, +q: Nat, +d: Nat, +y: A.Blk, +a: Nat, +low: Sp.Le(3n+c, q), +room: Sp.Le(1n+q, 3n+Nat.add(n, c)), +l: Sp.Le(d, a), +u: Sp.Le(1n+a, Nat.add(A.Blk.size(y), d)), h: Sp.Alt(Sp.Le(Nat.add(3n+n, c), d), Sp.Le(Nat.add(A.Blk.size(y), d), c))) -> {Nat.is_eq(q, a) == False{} : Bool}:
  match h:
    case Inl{+g}:
      M.ne.lt(q, a, L.lin([n, c, q, d, a], L.P{L.C{1n}, L.V{2n}}, L.V{4n}, [L.F{L.P{L.C{1n}, L.V{2n}}, L.P{L.C{3n}, L.P{L.V{0n}, L.V{1n}}}}, L.F{L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, L.V{3n}}, L.F{L.V{3n}, L.V{4n}}], (room, (g, (l, Unit{}))), {==}))
    case Inr{+g}:
      M.ne.gt(q, a, L.lin([Nat.add(A.Blk.size(y), d), c, q, a], L.P{L.C{1n}, L.V{3n}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.V{3n}}, L.V{0n}}, L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.C{3n}, L.V{1n}}, L.V{2n}}], (u, (g, (low, Unit{}))), {==}))

def Log.vs(x: A.Blk) -> List<&2, A.Ent>:
  match x:
    case A.Log{_, vs}:
      vs
    case _:
      Nil{}

def ent.pos(e: A.Ent) -> Sp.Le(1n, A.Ent.size(e)):
  match e:
    case A.Ent{_, _, _, _, _}:
      {==}

def fresh.log.go(+n: Nat, +vs: List<&2, A.Ent>, +c: Nat, +room: Sp.Le(1n+A.Ents.end(vs, c), 3n+Nat.add(n, c)), +e: A.Ent, +d: Nat, +m: Nat, +us: List<&2, A.Ent>, +a: Nat, +l: Sp.Le(3n+d, a), +u: Sp.Le(Nat.add(A.Ent.size(e), a), A.Ents.end(us, d)), +pos: Sp.Le(1n, A.Ent.size(e)), +fine: Sp.Le(A.Ents.end(us, d), 3n+Nat.add(m, d)),
  h: Sp.Alt(Sp.And({c == d : Nat}, {A.Log{n, vs} == A.Log{m, us} : A.Blk}), Sp.Alt(Sp.Le(Nat.add(3n+n, c), d), Sp.Le(Nat.add(3n+m, d), c)))) -> {Nat.is_eq(A.Ents.end(vs, c), a) == False{} : Bool}:
  match h:
    case Inl{Tuple{i, j}}:
      +g = {(%Equal.sym(Nat, c, d, i) : {A.Ents.end(vs, _) == A.Ents.end(us, d) : Nat}; Equal.cong(A.Blk, Nat, z => A.Ents.end(Log.vs(z), d), A.Log{n, vs}, A.Log{m, us}, j)) : {A.Ents.end(vs, c) == A.Ents.end(us, d) : Nat}}
      %Equal.sym(Nat, A.Ents.end(vs, c), A.Ents.end(us, d), g) : {Nat.is_eq(_, a) == False{} : Bool}
      M.ne.gt(A.Ents.end(us, d), a, L.lin([A.Ent.size(e), a, A.Ents.end(us, d)], L.P{L.C{1n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.F{L.C{1n}, L.V{0n}}], (u, (pos, Unit{})), {==}))
    case Inr{g}:
      fresh.apart(n, c, A.Ents.end(vs, c), d, A.Log{m, us}, a, Am.ents.low(vs, c), room, L.lin([d, a], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (l, Unit{}), {==}), L.lin([A.Ent.size(e), a, A.Ents.end(us, d), m, d], L.P{L.C{1n}, L.V{1n}}, L.P{L.P{L.C{3n}, L.V{3n}}, L.V{4n}}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.F{L.C{1n}, L.V{0n}}, L.F{L.V{2n}, L.P{L.C{3n}, L.P{L.V{3n}, L.V{4n}}}}], (u, (pos, (fine, Unit{}))), {==}), g)

def fresh.log.in(+ds: List<&2, A.Blk>, -ws: List<&2, Nt.Wd>, +n: Nat, +vs: List<&2, A.Ent>, +c: Nat, +room: Sp.Le(1n+A.Ents.end(vs, c), 3n+Nat.add(n, c)), +has: A.Dir.has(ds, c, A.Log{n, vs}), +a: Nat, +e: A.Ent, +d: Nat, +m: Nat, +us: List<&2, A.Ent>, +has2: A.Dir.has(ds, d, A.Log{m, us}), +fine: Sp.Le(A.Ents.end(us, d), 3n+Nat.add(m, d)),
  w: Sp.And(A.Ent.in(e, ws, a), Sp.And(Sp.Le(3n+d, a), Sp.Le(Nat.add(A.Ent.size(e), a), A.Ents.end(us, d))))) -> {Nat.is_eq(A.Ents.end(vs, c), a) == False{} : Bool}:
  (_, (l, u)) = w
  fresh.log.go(n, vs, c, room, e, d, m, us, a, l, u, ent.pos(e), fine, apart(ds, c, A.Log{n, vs}, d, A.Log{m, us}, has, has2))

def fresh.log.at(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +n: Nat, +vs: List<&2, A.Ent>, +c: Nat, +room: Sp.Le(1n+A.Ents.end(vs, c), 3n+Nat.add(n, c)), +has: A.Dir.has(ds, c, A.Log{n, vs}), +a: Nat, +e: A.Ent, +d: Nat, +m: Nat, +us: List<&2, A.Ent>, +has2: A.Dir.has(ds, d, A.Log{m, us}), g: A.Ents.has(us, d, a, e), b: Al.Block.is(A.Log{m, us}, d, ws, A.Dir.end(ds))) -> {Nat.is_eq(A.Ents.end(vs, c), a) == False{} : Bool}:
  (((+fine, _), (_, (_, (_, in)))), _) = b
  fresh.log.in(ds, ws, n, vs, c, room, has, a, e, d, m, us, has2, fine, Al.ents.word(us, ws, d, a, e, in, g))

def fresh.log(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +in: A.Dir.in(ds, ws), +n: Nat, +vs: List<&2, A.Ent>, +c: Nat, +room: Sp.Le(1n+A.Ents.end(vs, c), 3n+Nat.add(n, c)), +has: A.Dir.has(ds, c, A.Log{n, vs}), +a: Nat, +e: A.Ent, h: A.Dir.logs(ds, a, e)) -> {Nat.is_eq(A.Ents.end(vs, c), a) == False{} : Bool}:
  (+d, (+m, (+us, (+has2, g)))) = h
  fresh.log.at(ds, ws, n, vs, c, room, has, a, e, d, m, us, has2, g, Al.dir.block(ds, ws, d, A.Log{m, us}, in, has2))

def Log.no(x: A.Blk) -> Bool:
  match x:
    case A.Log{_, _}:
      True{}
    case _:
      False{}

def fresh.first.go(+n: Nat, +vs: List<&2, A.Ent>, +c: Nat, +room: Sp.Le(1n+A.Ents.end(vs, c), 3n+Nat.add(n, c)), +b: Nat, +t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, h: Sp.Alt(Sp.And({c == b : Nat}, {A.Log{n, vs} == A.Blk{t, k, es, us} : A.Blk}), Sp.Alt(Sp.Le(Nat.add(3n+n, c), b), Sp.Le(Nat.add(A.Block.size(A.Sh.r(t), Nt.Flat.size(k)), b), c)))) -> {Nat.is_eq(A.Ents.end(vs, c), 2n+b) == False{} : Bool}:
  match h:
    case Inl{Tuple{_, j}}:
      K.ft({Nat.is_eq(A.Ents.end(vs, c), 2n+b) == False{} : Bool}, Equal.cong(A.Blk, Bool, z => Log.no(z), A.Log{n, vs}, A.Blk{t, k, es, us}, j))
    case Inr{g}:
      fresh.apart(n, c, A.Ents.end(vs, c), b, A.Blk{t, k, es, us}, 2n+b, Am.ents.low(vs, c), room, L.lin([b], L.V{0n}, L.P{L.C{2n}, L.V{0n}}, [], Unit{}, {==}), L.lin([b, Nat.mul(Nt.Flat.size(k), A.Sh.r(t))], L.P{L.C{3n}, L.V{0n}}, L.P{L.P{L.C{3n}, L.V{1n}}, L.V{0n}}, [], Unit{}, {==}), g)

def fresh.olds(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +in: A.Dir.in(ds, ws), +n: Nat, +vs: List<&2, A.Ent>, +c: Nat, +room: Sp.Le(1n+A.Ents.end(vs, c), 3n+Nat.add(n, c)), +has: A.Dir.has(ds, c, A.Log{n, vs}), +t: A.Sh, us: List<&2, A.Old>, +b: Nat, first: {Nat.is_eq(A.Ents.end(vs, c), 2n+b) == False{} : Bool}, l: A.Olds.linked(t, us, b, ds)) -> A.Olds.fresh(A.Ents.end(vs, c), us, 2n+b):
  match us l:
    case Nil{} _:
      first
    case Con{A.Old{+a, +j, +w}, +rest} Tuple{lg, more}:
      (fresh.log(ds, ws, in, n, vs, c, room, has, a, A.Ent{t, b, A.Olds.top(rest, 2n+b), j, w}, lg), fresh.olds(ds, ws, in, n, vs, c, room, has, t, rest, b, first, more))

# LAW: the free room of a chunk is the address of no version of a block
def fresh.is(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +in: A.Dir.in(ds, ws), +n: Nat, +vs: List<&2, A.Ent>, +c: Nat, +room: Sp.Le(1n+A.Ents.end(vs, c), 3n+Nat.add(n, c)), +has: A.Dir.has(ds, c, A.Log{n, vs}), +t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +b: Nat, has2: A.Dir.has(ds, b, A.Blk{t, k, es, us}), l: A.Olds.linked(t, us, b, ds)) -> A.Olds.fresh(A.Ents.end(vs, c), us, 2n+b):
  fresh.olds(ds, ws, in, n, vs, c, room, has, t, us, b, fresh.first.go(n, vs, c, room, b, t, k, es, us, apart(ds, c, A.Log{n, vs}, b, A.Blk{t, k, es, us}, has, has2)), l)
