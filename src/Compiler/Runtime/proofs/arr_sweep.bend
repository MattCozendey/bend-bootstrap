# arrays: Rt.tidy.sweep, which frees the arrays that no word has
# ================================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./gc_steps.bend as Ss
import ./arr_spec.bend as A
import ./arr_mem.bend as Am
import ./arr_ops.bend as Ao
import ./arr_state.bend as As
import ./arr_seal.bend as Ase
import ./arr_take.bend as Ak
import ./arr_push.bend as Au
import ./arr_set.bend as Ast
import ./arr_fill.bend as Af
import ./arr_get.bend as Ag
import ./arr_gap.bend as Agp
import ./arr_marks.bend as Mk
import ./arr_live.bend as Li
import ./arr_room.bend as Ar
import ./arr_walk.bend as Wa
import ./arr_dir.bend as Ad
import ./arr_bare.bend as Ab
import ./arr_heap.bend as Ah
import ./arr_heal.bend as He
import ./arr_look.bend as Al
import ./arr_half.bend as Afh
import ./arr_made.bend as Ad2
import ./arr_copy.bend as Ac

# The directory from its first block on
# -------------------------------------

def Ups(ds: List<&2, A.Blk>, acc: List<&2, A.Blk>) -> List<&2, A.Blk>:
  match ds:
    case Nil{}:
      acc
    case Con{x, rest}:
      Ups(rest, Con{x, acc})

def ups.in(ds: List<&2, A.Blk>, +acc: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, in: A.Dir.in(ds, ws), h: Wa.Up.in(acc, ws, A.Dir.end(ds))) -> Wa.Up.in(Ups(ds, acc), ws, 8n):
  match ds in:
    case Nil{} _:
      h
    case Con{+x, +rest} Tuple{a, more}:
      ups.in(rest, Con{x, acc}, ws, more, (a, h))

def ups.end(ds: List<&2, A.Blk>, +acc: List<&2, A.Blk>) -> {Wa.Up.end(Ups(ds, acc), 8n) == Wa.Up.end(acc, A.Dir.end(ds)) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      ups.end(rest, Con{x, acc})

def ups.len(ds: List<&2, A.Blk>, +acc: List<&2, A.Blk>) -> {Wa.Up.len(Ups(ds, acc)) == Nat.add(Wa.Up.len(ds), Wa.Up.len(acc)) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +n = Wa.Up.len(rest)
      +a = Wa.Up.len(acc)
      Equal.trans(Nat, Wa.Up.len(Ups(rest, Con{x, acc})), Nat.add(n, 1n+a), 1n+Nat.add(n, a), ups.len(rest, Con{x, acc}), L.ring([n, a], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, {==}, {==}))

def kept.up(+x: A.Blk, +rest: List<&2, A.Blk>, +acc: List<&2, A.Blk>, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +e: Nat, h: Sp.And(Wa.Keep(rest, es, ws, e), Wa.Up.kept(Con{x, acc}, A.Dir.end(rest), es, ws, e))) -> Sp.And(Wa.Keep(Con{x, rest}, es, ws, e), Wa.Up.kept(acc, A.Dir.end(Con{x, rest}), es, ws, e)):
  (k, (a, more)) = h
  ((a, k), more)

def ups.kept(ds: List<&2, A.Blk>, +acc: List<&2, A.Blk>, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +e: Nat, h: Wa.Up.kept(Ups(ds, acc), 8n, es, ws, e)) -> Sp.And(Wa.Keep(ds, es, ws, e), Wa.Up.kept(acc, A.Dir.end(ds), es, ws, e)):
  match ds:
    case Nil{}:
      (Unit{}, h)
    case Con{+x, +rest}:
      kept.up(x, rest, acc, es, ws, e, ups.kept(rest, Con{x, acc}, es, ws, e, h))

def ups.tops(xs: List<&2, A.Blk>, +acc: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +f: Nt.Wd, +m: Ag.Reads(ds, f), +sub: Wa.Sub(xs, ds), h: Wa.Up.tops(acc, A.Dir.end(xs))) -> Wa.Up.tops(Ups(xs, acc), 8n):
  match xs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      +b = A.Dir.end(rest)
      ups.tops(rest, Con{x, acc}, ds, f, m, Wa.sub.down(ds, x, rest, sub), (Agp.dir.tops(ds, f, b, x, Wa.sub.has(ds, Con{x, rest}, b, x, sub, Inl{({==}, {==})}), m), h))

# What a sweep saves
# ------------------

def Is.one(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.num{1n}:
      True{}
    case _:
      False{}

def zero.one(-w: Nt.Wd, h: {w == Nt.Wd.num{0n} : Nt.Wd}, g: {w == Nt.Wd.num{1n} : Nt.Wd}) -> Empty:
  +e = {Equal.trans(Nt.Wd, Nt.Wd.num{0n}, w, Nt.Wd.num{1n}, Equal.sym(Nt.Wd, w, Nt.Wd.num{0n}, h), g) : {Nt.Wd.num{0n} == Nt.Wd.num{1n} : Nt.Wd}}
  K.ff(Empty, Equal.cong(Nt.Wd, Bool, v => Is.one(v), Nt.Wd.num{0n}, Nt.Wd.num{1n}, e))

def keep.has(ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +e: Nat, +b: Nat, +x: A.Blk, h: Wa.Keep(ds, es, ws, e), has: A.Dir.has(ds, b, x)) -> Sp.Alt(Wa.Dead(ws, e, b, x), A.Dir.has(es, b, Ab.Bare(x))):
  match ds h has:
    case Nil{} _ n:
      Empty.absurd(Sp.Alt(Wa.Dead(ws, e, b, x), A.Dir.has(es, b, Ab.Bare(x))), n)
    case Con{+y, +rest} Tuple{a, _} Inl{Tuple{eb, ey}}:
      %ey : Sp.Alt(Wa.Dead(ws, e, b, _), A.Dir.has(es, b, Ab.Bare(_)))
      %eb : Sp.Alt(Wa.Dead(ws, e, _, y), A.Dir.has(es, _, Ab.Bare(y)))
      a
    case Con{_, +rest} Tuple{_, more} Inr{l}:
      keep.has(rest, es, ws, e, b, x, more, l)

# a block with a mark stays
def keep.marked(+es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +e: Nat, +b: Nat, +x: A.Blk, one: A.Is(ws, Nat.add(Mk.Group(b), e), Nt.Wd.num{1n}), h: Sp.Alt(Wa.Dead(ws, e, b, x), A.Dir.has(es, b, Ab.Bare(x)))) -> A.Dir.has(es, b, Ab.Bare(x)):
  match h:
    case Inr{k}:
      k
    case Inl{Tuple{z, _}}:
      Empty.absurd(A.Dir.has(es, b, Ab.Bare(x)), zero.one(A.At(ws, Nat.add(Mk.Group(b), e)), z, one))

def Wd.at(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.ptr{_, _, a, uw1724}:
      a
    case Nt.Wd.arr{a, _, _, uw1725}:
      a
    case Nt.Wd.num{n}:
      n
    case _:
      0n

def Wd.s(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.arr{_, s, _, uw1726}:
      s
    case _:
      0n

def Wd.k(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.arr{_, _, k, uw1727}:
      k
    case _:
      0n

def sh.at(t: A.Sh, +b: Nat) -> {Wd.at(A.Sh.wd(t, b)) == b : Nat}:
  match t:
    case A.Sh{_, _, _}:
      {==}

def sh.same(+t: A.Sh, +u: A.Sh, +b: Nat, +c: Nat, -w: Nt.Wd, h: {w == A.Sh.wd(t, b) : Nt.Wd}, g: {w == A.Sh.wd(u, c) : Nt.Wd}) -> {b == c : Nat}:
  Equal.trans(Nat, b, Wd.at(A.Sh.wd(t, b)), c, Equal.sym(Nat, Wd.at(A.Sh.wd(t, b)), b, sh.at(t, b)),
    Equal.trans(Nat, Wd.at(A.Sh.wd(t, b)), Wd.at(A.Sh.wd(u, c)), c, Equal.cong(Nt.Wd, Nat, v => Wd.at(v), A.Sh.wd(t, b), A.Sh.wd(u, c), Equal.trans(Nt.Wd, A.Sh.wd(t, b), w, A.Sh.wd(u, c), Equal.sym(Nt.Wd, w, A.Sh.wd(t, b), h), g)), sh.at(u, c)))

# where the newest version c of the block at b is
def newest.word(+ds: List<&2, A.Blk>, +f: Nt.Wd, +ws: List<&2, Nt.Wd>, +rd: Ag.Reads(ds, f), +in: A.Dir.in(ds, ws), +b: Nat, +t: A.Sh, +m: Nat, +eb: List<&2, A.Row()>, +us: List<&2, A.Old>, +has: A.Dir.has(ds, b, A.Blk{t, m, eb, us})) -> Ag.Word.at(ds, ws, A.Olds.top(us, 2n+b), A.Sh.wd(t, b)):
  +y = {A.Blk{t, m, eb, us} : A.Blk}
  Ag.blk.word(y, ds, ws, in, A.Olds.top(us, 2n+b), t, b, eb, Ag.reads.linked(ds, f, b, y, rd, has), has, Al.dir.block(ds, ws, b, y, in, has), {==}, Ag.at.top(us, eb, 2n+b))

def newest.named(+ds: List<&2, A.Blk>, +f: Nt.Wd, +ws: List<&2, Nt.Wd>, +rd: Ag.Reads(ds, f), +in: A.Dir.in(ds, ws), +c: Nat, +b: Nat, +t: A.Sh, +m: Nat, +eb: List<&2, A.Row()>, +us: List<&2, A.Old>, +ec: {c == A.Olds.top(us, 2n+b) : Nat}, +has: A.Dir.has(ds, b, A.Blk{t, m, eb, us})) -> Mk.Named(ws, A.Dir.end(ds), c, t, b):
  %Equal.sym(Nat, c, A.Olds.top(us, 2n+b), ec) : Mk.Named(ws, A.Dir.end(ds), _, t, b)
  +a = A.Olds.top(us, 2n+b)
  +wd = {newest.word(ds, f, ws, rd, in, b, t, m, eb, us, has) : Ag.Word.at(ds, ws, a, A.Sh.wd(t, b))}
  +y = {A.Blk{t, m, eb, us} : A.Blk}
  (L.fst(A.Is(ws, a, A.Sh.wd(t, b)), Al.Held(ds, a, 1n), wd), (Al.held.high(ds, a, 1n, L.snd(A.Is(ws, a, A.Sh.wd(t, b)), Al.Held(ds, a, 1n), wd)),
    K.le.trans(3n+b, Nat.add(A.Blk.size(y), b), A.Dir.end(ds), Ase.size.head(t, Nt.Flat.size(m), b), Al.has.low(ds, b, y, has))))

# the scan can read the words after Rt.tidy.heal
def top.ok(+d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +f: Nt.Wd, +max: Nat, +flat: A.Flat.is(f, ds, max), +ws: List<&2, Nt.Wd>, +rd: Ag.Reads(ds, f), +in: A.Dir.in(ds, ws), +v: Nt.Wd, +w: Nt.Wd, h: He.Top(d0, ds, v, w)) -> Mk.Word.ok(w, ws, A.Dir.end(ds)):
  match h:
    case Inl{Tuple{no, e}}:
      Inl{(%Equal.sym(Nt.Wd, w, v, e) : Mk.No.arr(_); no)}
    case Inr{Tuple{+a, Tuple{+s, Tuple{+k, Tuple{+c, Tuple{+j, Tuple{+u, Tuple{+u2, Tuple{+z, Tuple{_, Tuple{ew, Tuple{_, Tuple{+b, Tuple{+t, Tuple{+m, Tuple{+eb, Tuple{+us, Tuple{+ec, Tuple{+has, Tuple{+le, Tuple{+at, _}}}}}}}}}}}}}}}}}}}}}:
      Inr{(c, (j, (k, (t, (b, (u2, (ew, (Afh.fits.of(f, ds, max, c, t, eb, j, k, flat, (b, (A.Blk{t, m, eb, us}, (has, ({==}, (%Equal.sym(Nat, c, A.Olds.top(us, 2n+b), ec) : {A.Vers.at(us, eb, 2n+b, _) == Some{eb} : Maybe<&2, List<&2, A.Row()>>}; Ag.at.top(us, eb, 2n+b)))))), le, at), newest.named(ds, f, ws, rd, in, c, b, t, m, eb, us, ec, has)))))))))}

def tops.ok(+d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +f: Nt.Wd, +max: Nat, +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +flat: A.Flat.is(f, ds, max), +ws: List<&2, Nt.Wd>, +rd: Ag.Reads(ds, f), +in: A.Dir.in(ds, ws), vs: List<&2, Nt.Wd>, ns: List<&2, Nt.Wd>, h: He.Tops(d0, ds, vs, ns)) -> Mk.Words.ok(ns, ws, A.Dir.end(ds)):
  match vs ns h:
    case Nil{} Nil{} _:
      Unit{}
    case Con{+v, +rest} Con{+w, +more} Tuple{a, b}:
      (top.ok(d0, ds, f, max, flat, ws, rd, in, v, w, a), tops.ok(d0, ds, f, max, hm, flat, ws, rd, in, rest, more, b))
    case Nil{} Con{+w, +more} n:
      Empty.absurd(Mk.Words.ok(Con{w, more}, ws, A.Dir.end(ds)), n)
    case Con{+v, +rest} Nil{} n:
      Empty.absurd(Mk.Words.ok(Nil{}, ws, A.Dir.end(ds)), n)

def tops.len(+d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, vs: List<&2, Nt.Wd>, ns: List<&2, Nt.Wd>, h: He.Tops(d0, ds, vs, ns)) -> {M.len(vs) == M.len(ns) : Nat}:
  match vs ns h:
    case Nil{} Nil{} _:
      {==}
    case Con{+v, +rest} Con{+w, +more} Tuple{_, b}:
      Equal.cong(Nat, Nat, n => 1n+n, M.len(rest), M.len(more), tops.len(d0, ds, rest, more, b))
    case Nil{} Con{+w, +more} n:
      Empty.absurd({M.len(Nil{}) == M.len(Con{w, more}) : Nat}, n)
    case Con{+v, +rest} Nil{} n:
      Empty.absurd({M.len(Con{v, rest}) == M.len(Nil{}) : Nat}, n)

# the newest version is the first one after the walk
def saved.arr(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +f: Nt.Wd, +ws: List<&2, Nt.Wd>, +rd: Ag.Reads(ds, f), +in: A.Dir.in(ds, ws), +keep: Wa.Keep(ds, es, ws, A.Dir.end(ds)), +c: Nat, +j: Nat, +k: Nat, +z: Sp.Tree, +u: A.Sh, +b2: Nat, +at: A.Is(ws, c, A.Sh.wd(u, b2)), +one: A.Is(ws, Nat.add(Mk.Group(b2), A.Dir.end(ds)), Nt.Wd.num{1n}), h: He.Newest(ds, c, j, k, z)) -> A.Arr(es, 2n+b2, j, k, z):
  (+b, (+t, (+m, (+eb, (+us, (+ec, (+has, more))))))) = h
  +nm = {newest.named(ds, f, ws, rd, in, c, b, t, m, eb, us, ec, has) : Mk.Named(ws, A.Dir.end(ds), c, t, b)}
  +bb = {sh.same(t, u, b, b2, A.At(ws, c), L.fst(A.Is(ws, c, A.Sh.wd(t, b)), Sp.And(Sp.Le(1n+c, A.Dir.end(ds)), Sp.Le(3n+b, A.Dir.end(ds))), nm), at) : {b == b2 : Nat}}
  +one2 = {(%Equal.sym(Nat, b, b2, bb) : A.Is(ws, Nat.add(Mk.Group(_), A.Dir.end(ds)), Nt.Wd.num{1n}); one) : A.Is(ws, Nat.add(Mk.Group(b), A.Dir.end(ds)), Nt.Wd.num{1n})}
  +y = {A.Blk{t, m, eb, us} : A.Blk}
  %bb : A.Arr(es, 2n+_, j, k, z)
  He.newest.arr(es, 2n+b, j, k, z, (b, (t, (m, (eb, (Nil{}, ({==}, (keep.marked(es, ws, A.Dir.end(ds), b, y, one2, keep.has(ds, es, ws, A.Dir.end(ds), b, y, keep, has)), more))))))))

def arr.no(+a: Nat, +i: Nat, +k: Nat, +u: Bool, h: Mk.No.arr(Nt.Wd.arr{a, i, k, u})) -> Empty:
  K.ft(Empty, K.some.inj(Bool, True{}, False{}, h))

def saved.of(+d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +f: Nt.Wd, +ws: List<&2, Nt.Wd>, +rd: Ag.Reads(ds, f), +in: A.Dir.in(ds, ws), +keep: Wa.Keep(ds, es, ws, A.Dir.end(ds)), +v: Nt.Wd, +w: Nt.Wd, +n: Nt.Wd, h: He.Top(d0, ds, v, w), g: Mk.Word.noted(w, n, ws, A.Dir.end(ds))) -> He.Same(d0, es, v, n):
  match h g:
    case Inl{Tuple{no, e}} Inl{Tuple{_, e2}}:
      Inl{(no, Equal.trans(Nt.Wd, n, w, v, e2, e))}
    case Inl{Tuple{no, e}} Inr{Tuple{+a, Tuple{+i, Tuple{+k, Tuple{+t, Tuple{+b, Tuple{+ua, Tuple{ew, _}}}}}}}}:
      Empty.absurd(He.Same(d0, es, v, n), arr.no(a, i, k, ua, (%ew : Mk.No.arr(_); %Equal.sym(Nt.Wd, w, v, e) : Mk.No.arr(_); no)))
    case Inr{Tuple{+a, Tuple{+s, Tuple{+k, Tuple{+c, Tuple{+j, Tuple{+u, Tuple{+u2, Tuple{+z, Tuple{_, Tuple{ew, _}}}}}}}}}}} Inl{Tuple{no, _}}:
      Empty.absurd(He.Same(d0, es, v, n), arr.no(c, j, k, u2, (%ew : Mk.No.arr(_); no)))
    case Inr{Tuple{+a, Tuple{+s, Tuple{+k, Tuple{+c, Tuple{+j, Tuple{+u, Tuple{+u2, Tuple{+z, Tuple{+ev, Tuple{+ew, Tuple{+arr, new}}}}}}}}}}}} Inr{Tuple{+c2, Tuple{+i, Tuple{+k2, Tuple{+t, Tuple{+b, Tuple{+ua, Tuple{+ew2, Tuple{+en, Tuple{Tuple{+at, _}, one}}}}}}}}}}:
      +ee = {Equal.trans(Nt.Wd, Nt.Wd.arr{c, j, k, u2}, w, Nt.Wd.arr{c2, i, k2, ua}, Equal.sym(Nt.Wd, w, Nt.Wd.arr{c, j, k, u2}, ew), ew2) : {Nt.Wd.arr{c, j, k, u2} == Nt.Wd.arr{c2, i, k2, ua} : Nt.Wd}}
      +e1 = {Equal.cong(Nt.Wd, Nat, x => Wd.at(x), Nt.Wd.arr{c, j, k, u2}, Nt.Wd.arr{c2, i, k2, ua}, ee) : {c == c2 : Nat}}
      +e2 = {Equal.cong(Nt.Wd, Nat, x => Wd.s(x), Nt.Wd.arr{c, j, k, u2}, Nt.Wd.arr{c2, i, k2, ua}, ee) : {j == i : Nat}}
      +e3 = {Equal.cong(Nt.Wd, Nat, x => Wd.k(x), Nt.Wd.arr{c, j, k, u2}, Nt.Wd.arr{c2, i, k2, ua}, ee) : {k == k2 : Nat}}
      Inr{(a, (s, (k, (2n+b, (j, (u, (ua, (z, (ev, ((%Equal.sym(Nat, j, i, e2) : {n == Nt.Wd.arr{2n+b, _, k, ua} : Nt.Wd}; %Equal.sym(Nat, k, k2, e3) : {n == Nt.Wd.arr{2n+b, i, _, ua} : Nt.Wd}; en), (arr,
        saved.arr(ds, es, f, ws, rd, in, keep, c, j, k, z, t, b, (%Equal.sym(Nat, c, c2, e1) : A.Is(ws, _, A.Sh.wd(t, b)); at), one, new))))))))))))}

def saved.all(+d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +f: Nt.Wd, +ws: List<&2, Nt.Wd>, +rd: Ag.Reads(ds, f), +in: A.Dir.in(ds, ws), +keep: Wa.Keep(ds, es, ws, A.Dir.end(ds)), vs: List<&2, Nt.Wd>, us: List<&2, Nt.Wd>, ns: List<&2, Nt.Wd>, h: He.Tops(d0, ds, vs, us), g: Mk.Words.noted(us, ns, ws, A.Dir.end(ds))) -> He.Sames(d0, es, vs, ns):
  match vs us ns h g:
    case Nil{} Nil{} Nil{} _ _:
      Unit{}
    case Con{+v, +vs1} Con{+u, +us1} Con{+n, +ns1} Tuple{a, b} Tuple{c, d}:
      (saved.of(d0, ds, es, f, ws, rd, in, keep, v, u, n, a, c), saved.all(d0, ds, es, f, ws, rd, in, keep, vs1, us1, ns1, b, d))
    case Nil{} Con{+u, +us1} +ns1 n _:
      Empty.absurd(He.Sames(d0, es, Nil{}, ns1), n)
    case Con{+v, +vs1} Nil{} +ns1 n _:
      Empty.absurd(He.Sames(d0, es, Con{v, vs1}, ns1), n)
    case Nil{} Nil{} Con{+n1, +ns1} _ n:
      Empty.absurd(He.Sames(d0, es, Nil{}, Con{n1, ns1}), n)
    case Con{+v, +vs1} Con{+u, +us1} Nil{} _ n:
      Empty.absurd(He.Sames(d0, es, Con{v, vs1}, Nil{}), n)

# The code
# --------

def Sweep.found(+y: Rt.Layout, +z: Nat, +fs: List<&2, Nt.Fun>) -> Data:
  Sp.And({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.sweep()}) == Some{Rt.Fun.tidy.sweep(y, z)} : Maybe<&2, Nt.Fun>}, Sp.And(He.Heal.found(fs), Sp.And(Ar.High.found(fs), Sp.And(Mk.Clear.found(fs), Sp.And(Mk.Scan.found(fs), Wa.Walk.found(y, z, fs))))))

def Sweep.run(+q: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(q, Nt.Fn.rt{Rt.Rt.tidy.sweep()}, [], s, fs)

# how many marks the directory of e words needs
def Need(+e: Nat) -> Nat:
  1n+Mk.Group(e)

def need.exp(+e: Nat, +fe: {Nt.Nat.fits(e) == True{} : Bool}, +fn: {Nt.Nat.fits(Need(e)) == True{} : Bool}) -> {Nt.Exp.op.run(Nt.Op.add{}, Mk.Group.exp(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{e})), Some{Nt.Wd.num{1n}}) == Some{Nt.Wd.num{Need(e)}} : Maybe<&2, Nt.Wd>}:
  +x = Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{e})
  Ao.op.at(Nt.Op.add{}, Mk.Group.exp(x), Some{Nt.Wd.num{1n}}, Nt.Wd.num{Mk.Group(e)}, Nt.Wd.num{1n}, Some{Nt.Wd.num{Need(e)}}, Wa.group.at(x, e, fe, Ao.plus(0n, e, e, K.add.zero(e), fe)), {==}, Ao.add(Mk.Group(e), 1n, Need(e), {==}, fn))

def top.moves(s: Nt.State, t: Nt.State, +tp: Nat, mv: As.Moves(s, t), h: Wa.Top.is(s, tp)) -> Wa.Top.is(t, tp):
  match s t mv:
    case Nt.State{_, +gs, _, _, _} Nt.State{_, +hs, _, _, _} Tuple{_, Tuple{e, _}}:
      %Equal.sym(List<&2, Nt.Wd>, hs, gs, e) : {Nt.Wds.get(_, Nt.Reg.top()) == Some{Nt.Wd.adr{tp}} : Maybe<&2, Nt.Wd>}
      h

# the state when Rt.tidy.heal starts
def First(+s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +z: Nat) -> Nt.State:
  Mk.At(s, ws, pg, 4n, Nt.Wd.num{Ft.Words(z)})

# there is no memory to give each version a block
def code.full(s: Nt.State, t: Nt.State, +y: Rt.Layout, +z: Nat, +q: Nat, +tp: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>, found: Sweep.found(y, z, fs), +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +t8: Sp.Le(8n, Nat.mul(pg, Nt.Page.words())), +tt: Wa.Top.is(s, tp),
  +hl: {He.Heal.run(q, Rt.Layout.old(y), tp, First(s, ws, pg, z), fs) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}) -> {Sweep.run(1n+q, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}:
  match s t:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nt.State{+m1, +gs1, +pages1, +max1, +oks1}:
      (code, _) = found
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +t0 = {Nt.State{m1, gs1, pages1, max1, oks1} : Nt.State}
      +old = {Nt.Wd.adr{Rt.Layout.old(y)} : Nt.Wd}
      D.fun.run(Rt.Fun.tidy.sweep(y, z), q, [], s0, fs, Nt.Res.ret{Nt.Wd.num{0n}, t0}, code, {==},
        (Nt.Wd.num{Ft.Words(z)}, (First(s0, ws, pg, z), (Ao.mul(Nt.Page.words(), z, fz), (Ao.store(s0, Nt.Wd.flat{ws, pg}, Some{Nt.Wd.adr{4n}}, 4n, Nt.Wd.num{Ft.Words(z)}, hf, {==}, K.le.trans(5n, 8n, Nat.mul(pg, Nt.Page.words()), {==}, t8)),
          ([old, Nt.Wd.adr{tp}], (Nt.Wd.none{}, (t0, (Ao.cons(Some{old}, old, Nt.Wds.cons(Nt.Wds.get(gs, 4n), Some{Nil{}}), [Nt.Wd.adr{tp}], {==}, Ao.cons(Nt.Wds.get(gs, 4n), Nt.Wd.adr{tp}, Some{Nil{}}, Nil{}, tt, {==})), (hl, Inl{({==}, (Nt.Wd.num{0n}, ({==}, {==})))}))))))))))

# there is no memory for the marks
def code.none(s: Nt.State, t: Nt.State, u: Nt.State, +y: Rt.Layout, +z: Nat, +q: Nat, +tp: Nat, +e: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, found: Sweep.found(y, z, fs), +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +t8: Sp.Le(8n, Nat.mul(pg, Nt.Page.words())), +tt: Wa.Top.is(s, tp),
  +hl: {He.Heal.run(q, Rt.Layout.old(y), tp, First(s, ws, pg, z), fs) == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}, +ht: {Nt.State.flat(t) == f : Nt.Wd}, +in0: Ao.In(f, 0n), +i0: A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{e}), +fe: {Nt.Nat.fits(e) == True{} : Bool}, +fn: {Nt.Nat.fits(Need(e)) == True{} : Bool},
  +hi: {Ar.High.run(q, Need(e), t, fs) == Nt.Res.ret{Nt.Wd.none{}, u} : Nt.Res}) -> {Sweep.run(1n+q, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, u} : Nt.Res}:
  match s t u:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nt.State{+m1, +gs1, +pages1, +max1, +oks1} Nt.State{+m2, +gs2, +pages2, +max2, +oks2}:
      (code, _) = found
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +t0 = {Nt.State{m1, gs1, pages1, max1, oks1} : Nt.State}
      +u0 = {Nt.State{m2, gs2, pages2, max2, oks2} : Nt.State}
      +old = {Nt.Wd.adr{Rt.Layout.old(y)} : Nt.Wd}
      +ne = Nt.Exp.op.run(Nt.Op.add{}, Mk.Group.exp(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{e})), Some{Nt.Wd.num{1n}})
      D.fun.run(Rt.Fun.tidy.sweep(y, z), q, [], s0, fs, Nt.Res.ret{Nt.Wd.num{0n}, u0}, code, {==},
        (Nt.Wd.num{Ft.Words(z)}, (First(s0, ws, pg, z), (Ao.mul(Nt.Page.words(), z, fz), (Ao.store(s0, Nt.Wd.flat{ws, pg}, Some{Nt.Wd.adr{4n}}, 4n, Nt.Wd.num{Ft.Words(z)}, hf, {==}, K.le.trans(5n, 8n, Nat.mul(pg, Nt.Page.words()), {==}, t8)),
          ([old, Nt.Wd.adr{tp}], (Nt.Wd.num{0n}, (t0, (Ao.cons(Some{old}, old, Nt.Wds.cons(Nt.Wds.get(gs, 4n), Some{Nil{}}), [Nt.Wd.adr{tp}], {==}, Ao.cons(Nt.Wds.get(gs, 4n), Nt.Wd.adr{tp}, Some{Nil{}}, Nil{}, tt, {==})), (hl, Inr{({==},
            (Nt.Wd.num{e}, (Ao.fetch(t0, f, Some{Nt.Wd.adr{0n}}, 0n, Nt.Wd.num{e}, ht, {==}, in0, i0),
              ([Nt.Wd.num{Need(e)}], (Nt.Wd.none{}, (u0, (Ao.cons(ne, Nt.Wd.num{Need(e)}, Some{Nil{}}, Nil{}, need.exp(e, fe, fn), {==}), (hi, Inl{({==}, (Nt.Wd.num{0n}, ({==}, {==})))}))))))))}))))))))))

# the memory of arrays, with the words 2, 3 and 5 empty
def Ws3(+f: Nt.Wd) -> List<&2, Nt.Wd>:
  Nt.Flat.sets(Nt.Flat.sets(Nt.Flat.ws(f), 2n, Nt.Wd.num{0n}), 3n, Nt.Wd.num{0n})

def Ws5(+f: Nt.Wd) -> List<&2, Nt.Wd>:
  Nt.Flat.sets(Ws3(f), 5n, Nt.Wd.num{0n})

# the state t after the marks have a place, when f is its memory
def Placed(+t: Nt.State, +f: Nt.Wd) -> Nt.State:
  Ao.With(Agp.Named.s(t, f, 0n, 0n), Nt.Wd.flat{Ws5(f), Nt.Flat.pages(f)})

def code.goes(s: Nt.State, t: Nt.State, u: Nt.State, v: Nt.State, w: Nt.State, +y: Rt.Layout, +z: Nat, +q: Nat, +tp: Nat, +e: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +f: Nt.Wd, +f2: Nt.Wd, +o: Nt.Res, +fs: List<&2, Nt.Fun>, found: Sweep.found(y, z, fs), +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +t8: Sp.Le(8n, Nat.mul(pg, Nt.Page.words())), +tt: Wa.Top.is(s, tp),
  +hl: {He.Heal.run(q, Rt.Layout.old(y), tp, First(s, ws, pg, z), fs) == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}, +ht: {Nt.State.flat(t) == f : Nt.Wd}, +in0: Ao.In(f, 0n), +i0: A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{e}), +fe: {Nt.Nat.fits(e) == True{} : Bool}, +fn: {Nt.Nat.fits(Need(e)) == True{} : Bool},
  +hi: {Ar.High.run(q, Need(e), t, fs) == Nt.Res.ret{Nt.Wd.num{e}, u} : Nt.Res}, +hu: {Nt.State.flat(u) == f2 : Nt.Wd}, +in8: Sp.Le(8n, A.Flat.end(f2)), +fa: {Nt.Nat.fits(Nat.add(Need(e), e)) == True{} : Bool},
  +cl: {Mk.Clear.run(q, e, Nat.add(Need(e), e), Placed(u, f2), fs) == Nt.Res.ret{Nt.Wd.num{0n}, v} : Nt.Res}, +tv: Wa.Top.is(v, tp), +sc: {Mk.Scan.run(q, Rt.Layout.old(y), tp, e, v, fs) == Nt.Res.ret{Nt.Wd.num{0n}, w} : Nt.Res},
  h: {Wa.Walk.run(q, 8n, 8n, e, 0n, 0n, w, fs) == o : Nt.Res}) -> {Sweep.run(1n+q, s, fs) == o : Nt.Res}:
  match s t u v w:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nt.State{+m1, +gs1, +pages1, +max1, +oks1} Nt.State{+m2, +gs2, +pages2, +max2, +oks2} Nt.State{+m3, +gs3, +pages3, +max3, +oks3} Nt.State{+m4, +gs4, +pages4, +max4, +oks4}:
      (code, _) = found
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +t0 = {Nt.State{m1, gs1, pages1, max1, oks1} : Nt.State}
      +u0 = {Nt.State{m2, gs2, pages2, max2, oks2} : Nt.State}
      +v0 = {Nt.State{m3, gs3, pages3, max3, oks3} : Nt.State}
      +w0 = {Nt.State{m4, gs4, pages4, max4, oks4} : Nt.State}
      +we = {Nt.Wd.adr{e} : Nt.Wd}
      +zero = {Nt.Wd.num{0n} : Nt.Wd}
      +g = Ao.Wrote(f2, 2n, zero)
      +g3 = {Nt.Wd.flat{Ws3(f2), Nt.Flat.pages(f2)} : Nt.Wd}
      +u1 = Ao.With(u0, g)
      +u3 = Agp.Named.s(u0, f2, 0n, 0n)
      +ae = {Ao.plus(0n, e, e, K.add.zero(e), fe) : {Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{e}) == Some{we} : Maybe<&2, Nt.Wd>}}
      +xe = Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{e})
      +ne = Nt.Exp.op.run(Nt.Op.add{}, Mk.Group.exp(xe), Some{Nt.Wd.num{1n}})
      +en = need.exp(e, fe, fn)
      +c = Nat.add(Need(e), e)
      +old = {Nt.Wd.adr{Rt.Layout.old(y)} : Nt.Wd}
      D.fun.run(Rt.Fun.tidy.sweep(y, z), q, [], s0, fs, o, code, {==},
        (Nt.Wd.num{Ft.Words(z)}, (First(s0, ws, pg, z), (Ao.mul(Nt.Page.words(), z, fz), (Ao.store(s0, Nt.Wd.flat{ws, pg}, Some{Nt.Wd.adr{4n}}, 4n, Nt.Wd.num{Ft.Words(z)}, hf, {==}, K.le.trans(5n, 8n, Nat.mul(pg, Nt.Page.words()), {==}, t8)),
          ([old, Nt.Wd.adr{tp}], (zero, (t0, (Ao.cons(Some{old}, old, Nt.Wds.cons(Nt.Wds.get(gs, 4n), Some{Nil{}}), [Nt.Wd.adr{tp}], {==}, Ao.cons(Nt.Wds.get(gs, 4n), Nt.Wd.adr{tp}, Some{Nil{}}, Nil{}, tt, {==})), (hl, Inr{({==},
            (Nt.Wd.num{e}, (Ao.fetch(t0, f, Some{Nt.Wd.adr{0n}}, 0n, Nt.Wd.num{e}, ht, {==}, in0, i0),
              ([Nt.Wd.num{Need(e)}], (Nt.Wd.num{e}, (u0, (Ao.cons(ne, Nt.Wd.num{Need(e)}, Some{Nil{}}, Nil{}, en, {==}), (hi, Inr{({==},
                (zero, (u1, ({==}, (Ao.store(u0, f2, Some{Nt.Wd.adr{2n}}, 2n, zero, hu, {==}, K.le.trans(3n, 8n, A.Flat.end(f2), {==}, in8)),
                (zero, (u3, ({==}, (Ao.store(u1, g, Some{Nt.Wd.adr{3n}}, 3n, zero, Ao.flat.with(u0, g), {==}, K.le.trans(4n, 8n, A.Flat.end(f2), {==}, in8)),
                (zero, (Placed(u0, f2), ({==}, (Ao.store(u3, g3, Some{Nt.Wd.adr{5n}}, 5n, zero, Ao.flat.with(u1, g3), {==}, K.le.trans(6n, 8n, A.Flat.end(f2), {==}, in8)),
                  ([we, Nt.Wd.adr{c}], (zero, (v0, (Ao.cons(xe, we, Nt.Wds.cons(Nt.Exp.op.run(Nt.Op.plus{}, xe, ne), Some{Nil{}}), [Nt.Wd.adr{c}], ae,
                      Ao.cons(Nt.Exp.op.run(Nt.Op.plus{}, xe, ne), Nt.Wd.adr{c}, Some{Nil{}}, Nil{}, Ao.op.at(Nt.Op.plus{}, xe, ne, we, Nt.Wd.num{Need(e)}, Some{Nt.Wd.adr{c}}, ae, en, Ao.plus(e, Need(e), c, {==}, fa)), {==})), (cl,
                    ([old, Nt.Wd.adr{tp}, we], (zero, (w0, (Ao.cons(Some{old}, old, Nt.Wds.cons(Nt.Wds.get(gs3, 4n), Nt.Wds.cons(xe, Some{Nil{}})), [Nt.Wd.adr{tp}, we], {==},
                        Ao.cons(Nt.Wds.get(gs3, 4n), Nt.Wd.adr{tp}, Nt.Wds.cons(xe, Some{Nil{}}), [we], tv, Ao.cons(xe, we, Some{Nil{}}, Nil{}, ae, {==}))), (sc,
                      ([Nt.Wd.adr{8n}, Nt.Wd.adr{8n}, we, zero, zero],
                        (Ao.cons(Some{Nt.Wd.adr{8n}}, Nt.Wd.adr{8n}, Nt.Wds.cons(Some{Nt.Wd.adr{8n}}, Nt.Wds.cons(xe, Some{[zero, zero]})), [Nt.Wd.adr{8n}, we, zero, zero], {==},
                          Ao.cons(Some{Nt.Wd.adr{8n}}, Nt.Wd.adr{8n}, Nt.Wds.cons(xe, Some{[zero, zero]}), [we, zero, zero], {==}, Ao.cons(xe, we, Some{[zero, zero]}, [zero, zero], ae, {==}))), h)))))))))))))))))))))))))}))))))))}))))))))))

# What a sweep needs
# ------------------

def dir.of(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, h: A.Flat.is(f, ds, max)) -> A.Dir.in(ds, Nt.Flat.ws(f)):
  (in, _) = h
  in

# word 5 is empty too
def low.five(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, h: A.Flat.is(Nt.Wd.flat{Ws3(f), Nt.Flat.pages(f)}, ds, max)) -> Wa.Low(Ws5(f), Nt.Flat.pages(f), max):
  (_, (_, (w1, (_, (one, most))))) = h
  +ps = {[Am.Put{5n, Nt.Wd.num{0n}}] : List<&2, Am.Put>}
  +pg = Nt.Flat.pages(f)
  (Af.w.one(pg, Nat.mul(pg, Nt.Page.words()), Ws3(f), ps, (Inr{{==}}, Unit{}), w1), (Am.sets.same(Ws3(f), 5n, Nt.Wd.num{0n}), (one, most)))

def dir.five(+f: Nt.Wd, +ds: List<&2, A.Blk>, +in: A.Dir.in(ds, Ws3(f))) -> A.Dir.in(ds, Ws5(f)):
  Am.dir.out(ds, [Am.Put{5n, Nt.Wd.num{0n}}], Ws3(f), (Inl{{==}}, Unit{}), in)

def fuel(+n: Nat, +q: Nat, +le: Sp.Le(1n+n, q)) -> {Nat.add(n, 1n+Nat.sub(q, 1n+n)) == q : Nat}:
  +j = Nat.sub(q, 1n+n)
  Equal.trans(Nat, Nat.add(n, 1n+j), 1n+Nat.add(n, j), q, L.ring([n, j], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, {==}, {==}), K.le.sub(1n+n, q, le))

def clear.at(+n: Nat, +q: Nat, +j: Nat, +ej: {Nat.add(n, 1n+j) == q : Nat}, +x: Nat, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>, +found: Mk.Clear.found(fs), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +hi: Sp.Le(Nat.add(n, x), Nat.mul(pg, Nt.Page.words()))) ->
  Mk.Cleared(n, x, ws, pg, s, Mk.Clear.run(q, x, Nat.add(n, x), s, fs)):
  %ej : Mk.Cleared(n, x, ws, pg, s, Mk.Clear.run(_, x, Nat.add(n, x), s, fs))
  Mk.clear.run(n, j, x, Nat.add(n, x), s, ws, pg, fs, found, hf, c, {==}, hi)

def walk.at(+xs: List<&2, A.Blk>, +q: Nat, +j: Nat, +ej: {Nat.add(Wa.Up.len(xs), 1n+j) == q : Nat}, +y: Rt.Layout, +z: Nat, +e: Nat, +pg: Nat, +max: Nat, +tp: Nat, +fs: List<&2, Nt.Fun>, +found: Wa.Walk.found(y, z, fs), +cap: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +ue: {Wa.Up.end(xs, 8n) == e : Nat}, +hj: Sp.Le(1n+Mk.Group(e), j), +fy: Sp.Le(Nat.add(Need(e), e), Nat.mul(pg, Nt.Page.words())),
  +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +ot: Sp.Le(Rt.Layout.old(y), tp), +ft: {Nt.Nat.fits(tp) == True{} : Bool}, +s: Nt.State, +ws: List<&2, Nt.Wd>, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +tt: Wa.Top.is(s, tp), +tops: Wa.Up.tops(xs, 8n), +st: Wa.Stand(xs, 8n, 8n, e, 0n, 0n, Nil{}, ws, pg, max)) ->
  Wa.Swept(xs, 8n, Nil{}, ws, max, e, s, Wa.Walk.run(q, 8n, 8n, e, 0n, 0n, s, fs)):
  %ej : Wa.Swept(xs, 8n, Nil{}, ws, max, e, s, Wa.Walk.run(_, 8n, 8n, e, 0n, 0n, s, fs))
  Wa.walk.run(xs, y, z, j, 8n, e, pg, max, tp, fs, found, cap, {==}, tops, ue, hj, fy, fz, ot, ft, s, ws, Nil{}, 8n, 0n, 0n, hf, tt, st)

def heal.at(+vs: List<&2, Nt.Wd>, +ds: List<&2, A.Blk>, +q: Nat, +j: Nat, +ej: {Nat.add(M.len(vs), 1n+j) == q : Nat}, +o: Nat, +y: Nat, +pages: Nat, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: He.Heal.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +cy: Ft.Cap(Sp.Pages.most(), Nat.mul(pages, Nt.Page.words())), +hy: Sp.Le(y, Nat.mul(pages, Nt.Page.words())), +steps: Sp.Le(Ac.Steps(max), j),
  +fines: He.Fines(ds, vs), +h: He.Heaps(vs, o, y, pages, max, ds, s)) -> He.Healed(ds, ds, vs, o, y, max, s, He.Heal.run(q, 2n+o, y, s, fs)):
  %ej : He.Healed(ds, ds, vs, o, y, max, s, He.Heal.run(_, 2n+o, y, s, fs))
  He.heal.run(vs, ds, ds, j, o, y, pages, max, s, fs, found, hm, cy, hy, steps, Ad.stay.after(ds, ds, Ad.stay.refl(ds)), fines, h)

def scan.at(+vs: List<&2, Nt.Wd>, +q: Nat, +j: Nat, +ej: {Nat.add(M.len(vs), 1n+j) == q : Nat}, +o: Nat, +y: Nat, +e: Nat, +pg: Nat, +pages: Nat, +fs: List<&2, Nt.Fun>, +found: Mk.Scan.found(fs), +c: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +cy: Ft.Cap(Sp.Pages.most(), Nat.mul(pages, Nt.Page.words())),
  +hy: Sp.Le(y, Nat.mul(pages, Nt.Page.words())), +hi: Sp.Le(Nat.add(Need(e), e), Nat.mul(pg, Nt.Page.words())), +s: Nt.State, +ws: List<&2, Nt.Wd>, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +h: Mk.Scans(vs, 2n+o, y, e, ws, s, pages)) ->
  Mk.Scanned(vs, o, y, e, Need(e), ws, pg, s, Mk.Scan.run(q, 2n+o, y, e, s, fs)):
  %ej : Mk.Scanned(vs, o, y, e, Need(e), ws, pg, s, Mk.Scan.run(_, 2n+o, y, e, s, fs))
  Mk.scan.run(vs, j, o, y, e, Need(e), pg, pages, fs, found, c, cy, hy, K.le.refl(Need(e)), hi, s, ws, hf, h)

def two.empty(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +h: A.Flat.is(f, ds, max)) -> A.Flat.is(Nt.Wd.flat{Ws3(f), Nt.Flat.pages(f)}, ds, max):
  Agp.named.is(f, ds, max, 0n, 0n, Inl{(Agp.named.two(Nt.Flat.ws(f), 0n, 0n), Am.sets.same(Nt.Flat.sets(Nt.Flat.ws(f), 2n, Nt.Wd.num{0n}), 3n, Nt.Wd.num{0n}))}, h)

def stand.of(+ds: List<&2, A.Blk>, +e: Nat, +ps: List<&2, Am.Put>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +ee: {A.Dir.end(ds) == e : Nat}, +in: A.Dir.in(ds, ws), +low: Wa.Low(ws, pg, max), +out: Am.Out(ps, 0n, e), bits: Mk.Bits(Need(e), Am.Puts(ps, ws), e)) -> Wa.Stand(Ups(ds, Nil{}), 8n, 8n, e, 0n, 0n, Nil{}, Am.Puts(ps, ws), pg, max):
  +le = {L.le.eq(A.Dir.end(ds), e, ee) : Sp.Le(A.Dir.end(ds), e)}
  +e8 = {K.le.trans(8n, A.Dir.end(ds), e, Am.end.low(ds), le) : Sp.Le(8n, e)}
  ((Unit{}, ({==}, Inl{{==}})), ((Inl{{==}}, K.le.of_zero(Nat.mul(pg, Nt.Page.words()))),
    (ups.in(ds, Nil{}, Am.Puts(ps, ws), Am.dir.out(ds, ps, ws, Am.out.less(ps, 0n, e, 8n, A.Dir.end(ds), {==}, le, out), in), Unit{}), (bits, (
      Wa.low.out(ps, ws, pg, max, Am.out.less(ps, 0n, e, 1n, 2n, {==}, K.le.trans(2n, 8n, e, {==}, e8), out), Am.out.less(ps, 0n, e, 5n, 6n, {==}, K.le.trans(6n, 8n, e, {==}, e8), out), low), Unit{})))))

# twice as many words as blocks
def len.end(ds: List<&2, A.Blk>) -> Sp.Le(Nat.add(Wa.Up.len(ds), Wa.Up.len(ds)), A.Dir.end(ds)):
  match ds:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +n = Wa.Up.len(rest)
      L.lin([n, A.Dir.end(rest), A.Blk.size(x)], L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.V{0n}}}, L.P{L.V{2n}, L.V{1n}}, [L.F{L.P{L.V{0n}, L.V{0n}}, L.V{1n}}, L.F{L.C{2n}, L.V{2n}}], (len.end(rest), (Agp.size.two(x), Unit{})), {==})

def group.le(+e: Nat) -> Sp.Le(Mk.Group(e), e):
  +a1 = Nt.Nat.half(e)
  +a2 = Nt.Nat.half(a1)
  +a3 = Nt.Nat.half(a2)
  +a4 = Nt.Nat.half(a3)
  +a5 = Nt.Nat.half(a4)
  +a6 = Nt.Nat.half(a5)
  K.le.trans(a6, a5, e, Mk.half.le(a5), K.le.trans(a5, a4, e, Mk.half.le(a4), K.le.trans(a4, a3, e, Mk.half.le(a3), K.le.trans(a3, a2, e, Mk.half.le(a2), K.le.trans(a2, a1, e, Mk.half.le(a1), Mk.half.le(e))))))

# the steps of the walk: n blocks, and then as many as the marks g of one block
def walk.steps(+n: Nat, +m: Nat, +g: Nat, +e: Nat, +q: Nat, +j: Nat, +ej: {Nat.add(n, 1n+j) == q : Nat}, +em: {n == m : Nat}, +hm: Sp.Le(Nat.add(m, m), e), +hg: Sp.Le(g, e), +hq: Sp.Le(4n+Nat.add(e, e), q)) -> Sp.Le(1n+g, j):
  %Equal.sym(Nat, n, m, em) : Sp.Le(1n+g, j)
  L.lin([n, m, g, e, q, j], L.P{L.C{1n}, L.V{2n}}, L.V{5n}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{1n}}, L.V{3n}}, L.F{L.V{2n}, L.V{3n}}, L.F{L.P{L.C{4n}, L.P{L.V{3n}, L.V{3n}}}, L.V{4n}}, L.F{L.V{4n}, L.P{L.V{0n}, L.P{L.C{1n}, L.V{5n}}}}],
    (L.le.eq(n, m, em), (hm, (hg, (hq, (L.eq.le(q, Nat.add(n, 1n+j), ej), Unit{}))))), {==})

def half.lt(+n: Nat) -> Sp.Le(1n+Nt.Nat.half(2n+n), 2n+n):
  Mk.half.le(n)

def rest.le(+a: Nat) -> Sp.Le(Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(a))))), a):
  +a1 = Nt.Nat.half(a)
  +a2 = Nt.Nat.half(a1)
  +a3 = Nt.Nat.half(a2)
  +a4 = Nt.Nat.half(a3)
  +a5 = Nt.Nat.half(a4)
  K.le.trans(a5, a4, a, Mk.half.le(a4), K.le.trans(a4, a3, a, Mk.half.le(a3), K.le.trans(a3, a2, a, Mk.half.le(a2), K.le.trans(a2, a1, a, Mk.half.le(a1), Mk.half.le(a)))))

def need.steps(+g: Nat, +e: Nat, +le: Sp.Le(g, e)) -> Sp.Le(2n+g, 4n+Nat.add(e, e)):
  L.lin([g, e], L.P{L.C{2n}, L.V{0n}}, L.P{L.C{4n}, L.P{L.V{1n}, L.V{1n}}}, [L.F{L.V{0n}, L.V{1n}}], (le, Unit{}), {==})

# a directory has more words than marks
def need.le(e: Nat, le: Sp.Le(8n, e)) -> Sp.Le(Need(e), e):
  match e:
    case 0n:
      K.ff(Sp.Le(Need(0n), 0n), le)
    case 1n:
      K.ff(Sp.Le(Need(1n), 1n), le)
    case 2n+(+p):
      +a1 = Nt.Nat.half(2n+p)
      K.le.trans(1n+Mk.Group(2n+p), 1n+a1, 2n+p, rest.le(a1), half.lt(p))

def four.is(+ws: List<&2, Nt.Wd>, +pg: Nat, +z: Nat, +ds: List<&2, A.Blk>, +max: Nat, +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, h: A.Flat.is(Nt.Wd.flat{ws, pg}, ds, max)) -> A.Flat.is(Nt.Wd.flat{Nt.Flat.sets(ws, 4n, Nt.Wd.num{Ft.Words(z)}), pg}, ds, max):
  (in, ((w0, (gap, (_, (lg, n6)))), (w1, more))) = h
  +w = {Nt.Wd.num{Ft.Words(z)} : Nt.Wd}
  +ps = {[Am.Put{4n, w}] : List<&2, Am.Put>}
  (Am.dir.out(ds, ps, ws, (Inl{{==}}, Unit{}), in), ((Af.w.zero(ds, ws, ps, (Inr{{==}}, Unit{}), w0), (Af.gap.stay(ds, ds, ws, ps, (Inr{{==}}, Unit{}), +b => +n => g => g, gap), ((Ft.Words(z), (Am.sets.same(ws, 4n, w), fz)),
    (Af.log.stay(ds, ws, ps, (Inl{{==}}, Unit{}), lg), Af.num.stay(ws, ps, 5n, 7n, 6n, {==}, {==}, (Inl{{==}}, Unit{}), n6))))), (Af.w.one(pg, Nat.mul(pg, Nt.Page.words()), ws, ps, (Inr{{==}}, Unit{}), w1), more)))

def ask.of(+n: Nat, +top: Nat, +a: U32, +le: Sp.Le(n, top), h: Sp.Le(top, U32.to_nat(a))) -> Sp.Le(n, U32.to_nat(a)):
  K.le.trans(n, top, U32.to_nat(a), le, h)

def need.ask(+n: Nat, +top: Nat, +c: Ft.Cap(Sp.Pages.most(), top), +le: Sp.Le(n, top)) -> Sp.Le(n, U32.to_nat(Sp.Ask.most())):
  ask.of(n, top, Sp.Ask.most(), le, Ft.cap.ask(top, c))

def tops.sames(+d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, vs: List<&2, Nt.Wd>, ns: List<&2, Nt.Wd>, h: He.Tops(d0, ds, vs, ns)) -> He.Sames(d0, ds, vs, ns):
  match vs ns h:
    case Nil{} Nil{} _:
      Unit{}
    case Con{+v, +rest} Con{+w, +more} Tuple{a, b}:
      (He.top.same(d0, ds, v, w, a), tops.sames(d0, ds, rest, more, b))
    case Nil{} Con{+w, +more} n:
      Empty.absurd(He.Sames(d0, ds, Nil{}, Con{w, more}), n)
    case Con{+v, +rest} Nil{} n:
      Empty.absurd(He.Sames(d0, ds, Con{v, rest}, Nil{}), n)

# the first word still says where the blocks end
def ends.some(+s: Nt.State, +t: Nt.State, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +i0: A.Is(Nt.Flat.ws(Nt.State.flat(s)), 0n, Nt.Wd.num{A.Dir.end(ds)}), g: He.Grew(s, t, es), h: A.Ends.at(es, Nt.Flat.ws(Nt.State.flat(t)))) -> A.Is(Nt.Flat.ws(Nt.State.flat(t)), 0n, Nt.Wd.num{A.Dir.end(es)}):
  match g h:
    case _ Inr{i}:
      i
    case Inr{Tuple{+b, Tuple{+x, Tuple{_, has}}}} Inl{Tuple{_, e}}:
      Empty.absurd(A.Is(Nt.Flat.ws(Nt.State.flat(t)), 0n, Nt.Wd.num{A.Dir.end(es)}), (%e : A.Dir.has(_, b, x); has))
    case Inl{+e} Inl{Tuple{z, _}}:
      +i1 = {(%Equal.sym(Nt.Wd, Nt.State.flat(t), Nt.State.flat(s), e) : A.Is(Nt.Flat.ws(_), 0n, Nt.Wd.num{A.Dir.end(ds)}); i0) : A.Is(Nt.Flat.ws(Nt.State.flat(t)), 0n, Nt.Wd.num{A.Dir.end(ds)})}
      +w = A.At(Nt.Flat.ws(Nt.State.flat(t)), 0n)
      +n = {Equal.cong(Nt.Wd, Nat, v => Wd.at(v), Nt.Wd.num{A.Dir.end(ds)}, Nt.Wd.num{0n}, Equal.trans(Nt.Wd, Nt.Wd.num{A.Dir.end(ds)}, w, Nt.Wd.num{0n}, Equal.sym(Nt.Wd, w, Nt.Wd.num{A.Dir.end(ds)}, i1), z)) : {A.Dir.end(ds) == 0n : Nat}}
      K.ff(A.Is(Nt.Flat.ws(Nt.State.flat(t)), 0n, Nt.Wd.num{A.Dir.end(es)}), (%n : Sp.Le(8n, _); Am.end.low(ds)))

def ends.of(+ds: List<&2, A.Blk>, +f: Nt.Wd, +max: Nat, h: A.Flat.is(f, ds, max)) -> A.Ends.at(ds, Nt.Flat.ws(f)):
  (_, ((w0, _), _)) = h
  w0

# The sweep
# ---------

# the state s, whose arrays are ds, is ready for the sweep of the words vs from 2+o to tp
def Sure(+y: Rt.Layout, +z: Nat, +q: Nat, +o: Nat, +tp: Nat, +pages: Nat, +max: Nat, +ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat) -> Data:
  Sp.And(Sp.And({Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, Sp.And(A.Is(ws, 0n, Nt.Wd.num{A.Dir.end(ds)}), Sp.And(He.Heaps(vs, o, tp, pages, max, ds, s), He.Fines(ds, vs)))),
    Sp.And(Sp.And(Sp.Le(max, U32.to_nat(Sp.Pages.most())), Sp.And(Sp.Le(pages, U32.to_nat(Sp.Pages.most())), Sp.And(Sp.Le(tp, Nat.mul(pages, Nt.Page.words())), Sp.And(Wa.Top.is(s, tp), {2n+o == Rt.Layout.old(y) : Nat})))),
      Sp.And({Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, Sp.Le(Nat.add(M.len(vs), 1n+Ac.Steps(max)), q))))

# after a sweep the words vs of ds are ns, which stand for the same in es
def Tidied(+ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +o: Nat, +tp: Nat, +max: Nat, +s: Nt.State, +r: Nt.Res) -> Data:
  Hp.Ex(Nt.State, t => Hp.Ex(List<&2, A.Blk>, es => Hp.Ex(List<&2, Nt.Wd>, ns => Sp.And({r == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}, Sp.And(Ah.Shift(o, tp, s, t), Sp.And(A.Flat.is(Nt.State.flat(t), es, max), Sp.And({Hp.Mem.words(M.len(vs), Sp.State.mem(t), 2n+o) == ns : List<&2, Nt.Wd>}, He.Sames(ds, es, vs, ns))))))))

# After Rt.array.high there is a place for the marks at e. The words of arrays are ws there, and
# the walk starts in the state w, with the marks
def Marked(+q: Nat, +o: Nat, +e: Nat, +tp: Nat, +vs: List<&2, Nt.Wd>, +t2: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(List<&2, Am.Put>, ps => Hp.Ex(Nt.State, v => Hp.Ex(Nt.State, w => Hp.Ex(List<&2, Nt.Wd>, ns => Sp.And({Mk.Clear.run(q, e, Nat.add(Need(e), e), t2, fs) == Nt.Res.ret{Nt.Wd.num{0n}, v} : Nt.Res}, Sp.And({Mk.Scan.run(q, 2n+o, tp, e, v, fs) == Nt.Res.ret{Nt.Wd.num{0n}, w} : Nt.Res},
    Sp.And(As.Moves(t2, v), Sp.And(Ah.Shift(o, tp, t2, w), Sp.And({Nt.State.flat(w) == Nt.Wd.flat{Am.Puts(ps, ws), pg} : Nt.Wd}, Sp.And(Am.Out(ps, 0n, e), Sp.And(Mk.Bits(Need(e), Am.Puts(ps, ws), e), Sp.And({Hp.Mem.words(M.len(vs), Sp.State.mem(w), 2n+o) == ns : List<&2, Nt.Wd>}, Mk.Words.noted(vs, ns, Am.Puts(ps, ws), e)))))))))))))

def out.app(xs: List<&2, Am.Put>, +ys: List<&2, Am.Put>, +lo: Nat, +hi: Nat, h: Am.Out(xs, lo, hi), g: Am.Out(ys, lo, hi)) -> Am.Out(Au.Then(xs, ys), lo, hi):
  match xs h:
    case Nil{} _:
      g
    case Con{Am.Put{_, _}, +rest} Tuple{a, more}:
      (a, out.app(rest, ys, lo, hi, more, g))

def marked.scan(+q: Nat, +o: Nat, +e: Nat, +tp: Nat, +vs: List<&2, Nt.Wd>, +t2: Nt.State, +u: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +ps: List<&2, Am.Put>, +fs: List<&2, Nt.Fun>, +cl: {Mk.Clear.run(q, e, Nat.add(Need(e), e), t2, fs) == Nt.Res.ret{Nt.Wd.num{0n}, u} : Nt.Res}, +mv: As.Moves(t2, u), +out: Am.Out(ps, 0n, e), +bits: Mk.Bits(Need(e), Am.Puts(ps, ws), e),
  h: Mk.Scanned(vs, o, tp, e, Need(e), Am.Puts(ps, ws), pg, u, Mk.Scan.run(q, 2n+o, tp, e, u, fs))) -> Marked(q, o, e, tp, vs, t2, ws, pg, fs):
  (+qs, (+v, (+ns, (er, (+sh, (fl, (+ones, (wd, noted)))))))) = h
  +w1 = Am.Puts(ps, ws)
  +rs = Au.Then(ps, qs)
  +eq = {Equal.sym(List<&2, Nt.Wd>, Am.Puts(rs, ws), Am.Puts(qs, w1), Au.then.puts(ps, qs, ws)) : {Am.Puts(qs, w1) == Am.Puts(rs, ws) : List<&2, Nt.Wd>}}
  (rs, (u, (v, (ns, (cl, (er, (mv, (Ah.shift.trans(o, tp, t2, u, v, Ah.shift.of(o, tp, t2, u, mv), sh), ((%eq : {Nt.State.flat(v) == Nt.Wd.flat{_, pg} : Nt.Wd}; fl), (out.app(ps, qs, 0n, e, out, Mk.ones.out(qs, e, Nat.add(Need(e), e), ones)),
    ((%eq : Mk.Bits(Need(e), _, e); Mk.ones.bits(qs, Need(e), w1, e, e, Nat.add(Need(e), e), ones, bits)), (wd, (%eq : Mk.Words.noted(vs, ns, _, e); noted)))))))))))))

def scans.of(+vs: List<&2, Nt.Wd>, +o: Nat, +tp: Nat, +e: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +t: Nt.State, +pages: Nat, +mv: As.Moves(s, t), +same: {Hp.Mem.words(M.len(vs), Sp.State.mem(s), 2n+o) == vs : List<&2, Nt.Wd>}, +ey: {Nat.add(M.len(vs), 2n+o) == tp : Nat}, +ep: {Ah.State.pages(s) == pages : Nat}, ok: Mk.Words.ok(vs, ws, e)) -> Mk.Scans(vs, 2n+o, tp, e, ws, t, pages):
  +n = M.len(vs)
  (Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(n, Sp.State.mem(t), 2n+o), Hp.Mem.words(n, Sp.State.mem(s), 2n+o), vs, Ah.moves.words(n, s, t, o, mv), same), (ok, (ey, Equal.trans(Nat, Ah.State.pages(t), Ah.State.pages(s), pages, Ah.shift.pages(o, tp, s, t, Ah.shift.of(o, tp, s, t, mv)), ep))))

def keep.fst(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +e: Nat, h: Sp.And(Wa.Keep(ds, es, ws, e), Wa.Up.kept(Nil{}, A.Dir.end(ds), es, ws, e))) -> Wa.Keep(ds, es, ws, e):
  (k, _) = h
  k

# the walk ended
def swept.tidied(+d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +us: List<&2, Nt.Wd>, +ns: List<&2, Nt.Wd>, +o: Nat, +tp: Nat, +max: Nat, +s: Nt.State, +v: Nt.State, +f: Nt.Wd, +ws: List<&2, Nt.Wd>, +r: Nt.Res, +x: Nt.Res, +rd: Ag.Reads(ds, f), +in: A.Dir.in(ds, ws), +tops: He.Tops(d0, ds, vs, us), +noted: Mk.Words.noted(us, ns, ws, A.Dir.end(ds)), +sh: Ah.Shift(o, tp, s, v), +wd: {Hp.Mem.words(M.len(us), Sp.State.mem(v), 2n+o) == ns : List<&2, Nt.Wd>}, up: @+w: Nt.Res -> {r == w : Nt.Res} -> {x == w : Nt.Res}, h: Wa.Swept(Ups(ds, Nil{}), 8n, Nil{}, ws, max, A.Dir.end(ds), v, r)) -> Tidied(d0, vs, o, tp, max, s, x):
  (+t, (+es, (er, (+m2, (is0, (_, kept)))))) = h
  +n = M.len(us)
  +e = A.Dir.end(ds)
  (t, (es, (ns, (up(Nt.Res.ret{Nt.Wd.num{0n}, t}, er), (Ah.shift.trans(o, tp, s, v, t, sh, Ah.shift.of(o, tp, v, t, m2)), (is0, ((%Equal.sym(Nat, M.len(vs), n, tops.len(d0, ds, vs, us, tops)) : {Hp.Mem.words(_, Sp.State.mem(t), 2n+o) == ns : List<&2, Nt.Wd>}; Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(n, Sp.State.mem(t), 2n+o), Hp.Mem.words(n, Sp.State.mem(v), 2n+o), ns, Ah.moves.words(n, v, t, o, m2), wd)),
    saved.all(d0, ds, es, f, ws, rd, in, keep.fst(ds, es, ws, e, ups.kept(ds, Nil{}, es, ws, e, kept)), vs, us, ns, tops, noted))))))))

# numbers of a sweep of ds in the memory f
def Sizes(+ds: List<&2, A.Blk>, +f: Nt.Wd, +q: Nat) -> Data:
  Sp.And(Sp.Le(Nat.add(Need(A.Dir.end(ds)), A.Dir.end(ds)), A.Flat.end(f)), Sp.And(Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), Sp.Le(4n+Nat.add(A.Dir.end(ds), A.Dir.end(ds)), q)))

def cap.mul(+k: U32, +f: Nt.Wd, c: Ft.Cap(k, A.Flat.end(f))) -> Ft.Cap(k, Nat.mul(Nt.Flat.pages(f), Nt.Page.words())):
  c

# the walk, from the state w with the marks on
def sweep.walk(+y: Rt.Layout, +z: Nat, +q: Nat, +o: Nat, +tp: Nat, +max: Nat, +d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +us: List<&2, Nt.Wd>, +ns: List<&2, Nt.Wd>, +s: Nt.State, +f: Nt.Wd, +ps: List<&2, Am.Put>, +w: Nt.State, +x: Nt.Res, +fs: List<&2, Nt.Fun>, +found: Wa.Walk.found(y, z, fs),
  +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +ot: Sp.Le(Rt.Layout.old(y), tp), +ft: {Nt.Nat.fits(tp) == True{} : Bool}, sizes: Sizes(ds, f, q), +sh: Ah.Shift(o, tp, s, w), +hf: {Nt.State.flat(w) == Nt.Wd.flat{Am.Puts(ps, Ws5(f)), Nt.Flat.pages(f)} : Nt.Wd}, +tt: Wa.Top.is(w, tp), +rd: Ag.Reads(ds, f), +in: A.Dir.in(ds, Ws5(f)), +low: Wa.Low(Ws5(f), Nt.Flat.pages(f), max), +out: Am.Out(ps, 0n, A.Dir.end(ds)), +bits: Mk.Bits(Need(A.Dir.end(ds)), Am.Puts(ps, Ws5(f)), A.Dir.end(ds)),
  +tops: He.Tops(d0, ds, vs, us), +noted: Mk.Words.noted(us, ns, Am.Puts(ps, Ws5(f)), A.Dir.end(ds)), +wd: {Hp.Mem.words(M.len(us), Sp.State.mem(w), 2n+o) == ns : List<&2, Nt.Wd>}, up: @+r: Nt.Res -> {Wa.Walk.run(q, 8n, 8n, A.Dir.end(ds), 0n, 0n, w, fs) == r : Nt.Res} -> {x == r : Nt.Res}) -> Tidied(d0, vs, o, tp, max, s, x):
  (+room, (+c, hq0)) = sizes
  +hq = {hq0 : Sp.Le(4n+Nat.add(A.Dir.end(ds), A.Dir.end(ds)), q)}
  +e = A.Dir.end(ds)
  +xs = Ups(ds, Nil{})
  +n = Wa.Up.len(xs)
  +m = Wa.Up.len(ds)
  +em = {Equal.trans(Nat, n, Nat.add(m, 0n), m, ups.len(ds, Nil{}), K.add.zero(m)) : {n == m : Nat}}
  +hm = {len.end(ds) : Sp.Le(Nat.add(m, m), e)}
  +nq = {(%Equal.sym(Nat, n, m, em) : Sp.Le(1n+_, q); L.lin([m, e, q], L.P{L.C{1n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.V{0n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.C{4n}, L.P{L.V{1n}, L.V{1n}}}, L.V{2n}}], (hm, (hq, Unit{})), {==})) : Sp.Le(1n+n, q)}
  +ej = fuel(n, q, nq)
  +ws5 = Am.Puts(ps, Ws5(f))
  +pg = Nt.Flat.pages(f)
  swept.tidied(d0, ds, vs, us, ns, o, tp, max, s, w, f, ws5, Wa.Walk.run(q, 8n, 8n, e, 0n, 0n, w, fs), x, rd, Am.dir.out(ds, ps, Ws5(f), Am.out.less(ps, 0n, e, 8n, e, {==}, K.le.refl(e), out), in), tops, noted, sh, wd, up,
    walk.at(xs, q, Nat.sub(q, 1n+n), ej, y, z, e, pg, max, tp, fs, found, cap.mul(Sp.Pages.most(), f, c), ups.end(ds, Nil{}), walk.steps(n, m, Mk.Group(e), e, q, Nat.sub(q, 1n+n), ej, em, hm, group.le(e), hq), room, fz, ot, ft, w, ws5, hf, tt, ups.tops(ds, Nil{}, ds, f, rd, Wa.sub.refl(ds), Unit{}), stand.of(ds, e, ps, Ws5(f), pg, max, {==}, in, low, out, bits)))

def Marks.ready(+q: Nat, +o: Nat, +tp: Nat, +pages: Nat, +us: List<&2, Nt.Wd>, +u: Nt.State) -> Data:
  Sp.And({Hp.Mem.words(M.len(us), Sp.State.mem(u), 2n+o) == us : List<&2, Nt.Wd>}, Sp.And({Nat.add(M.len(us), 2n+o) == tp : Nat}, Sp.And({Ah.State.pages(u) == pages : Nat}, Sp.And(Ft.Cap(Sp.Pages.most(), Nat.mul(pages, Nt.Page.words())), Sp.And(Sp.Le(tp, Nat.mul(pages, Nt.Page.words())), Sp.Le(1n+M.len(us), q))))))

def marked.clear(+d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +us: List<&2, Nt.Wd>, +q: Nat, +o: Nat, +tp: Nat, +pages: Nat, +max: Nat, +f: Nt.Wd, +u: Nt.State, +t2: Nt.State, +fs: List<&2, Nt.Fun>, +found: Mk.Scan.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +flat: A.Flat.is(f, ds, max), +rd: Ag.Reads(ds, f), +in: A.Dir.in(ds, Ws5(f)), +sizes: Sizes(ds, f, q), +tops: He.Tops(d0, ds, vs, us), +ready: Marks.ready(q, o, tp, pages, us, u), +mt: As.Moves(u, t2),
  h: Mk.Cleared(Need(A.Dir.end(ds)), A.Dir.end(ds), Ws5(f), Nt.Flat.pages(f), t2, Mk.Clear.run(q, A.Dir.end(ds), Nat.add(Need(A.Dir.end(ds)), A.Dir.end(ds)), t2, fs))) -> Marked(q, o, A.Dir.end(ds), tp, us, t2, Ws5(f), Nt.Flat.pages(f), fs):
  (room, (c, _)) = sizes
  (same, (ey, (ep, (pp, (+hy, hq))))) = ready
  (+ps, (+v, ((er, (+mv, fl)), (+out, bits)))) = h
  +e = A.Dir.end(ds)
  +ws = Am.Puts(ps, Ws5(f))
  marked.scan(q, o, e, tp, us, t2, v, Ws5(f), Nt.Flat.pages(f), ps, fs, er, mv, out, bits,
    scan.at(us, q, Nat.sub(q, 1n+M.len(us)), fuel(M.len(us), q, hq), o, tp, e, Nt.Flat.pages(f), pages, fs, found, cap.mul(Sp.Pages.most(), f, c), pp, hy, room, v, ws, fl,
      scans.of(us, o, tp, e, ws, u, v, pages, As.moves.trans(u, t2, v, mt, mv), same, ey, ep, tops.ok(d0, ds, f, max, hm, flat, ws, rd, Am.dir.out(ds, ps, Ws5(f), Am.out.less(ps, 0n, e, 8n, e, {==}, K.le.refl(e), out), in), vs, us, tops))))

def top.shift(-o: Nat, s: Nt.State, t: Nt.State, +tp: Nat, sh: Ah.Shift(o, tp, s, t), h: Wa.Top.is(s, tp)) -> Wa.Top.is(t, tp):
  match s t sh:
    case Nt.State{_, +gs, _, _, _} Nt.State{_, +hs, _, _, _} Tuple{_, Tuple{e, _}}:
      %Equal.sym(List<&2, Nt.Wd>, hs, gs, e) : {Nt.Wds.get(_, Nt.Reg.top()) == Some{Nt.Wd.adr{tp}} : Maybe<&2, Nt.Wd>}
      h

def placed.moves(+u: Nt.State, +f: Nt.Wd) -> As.Moves(u, Placed(u, f)):
  Ak.step.moves(u, Agp.Named.s(u, f, 0n, 0n), Nt.Wd.flat{Ws5(f), Nt.Flat.pages(f)}, Agp.named.moves(u, f, 0n, 0n))

def sweep.end(+y: Rt.Layout, +z: Nat, +q: Nat, +o: Nat, +tp: Nat, +max: Nat, +d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +us: List<&2, Nt.Wd>, +s: Nt.State, +u: Nt.State, +x: Nt.Res, +fs: List<&2, Nt.Fun>, +fw: Wa.Walk.found(y, z, fs), +sizes: Sizes(ds, Nt.State.flat(u), q), +tops: He.Tops(d0, ds, vs, us), +sh: Ah.Shift(o, tp, s, u), +tt: Wa.Top.is(u, tp),
  +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +ot: Sp.Le(Rt.Layout.old(y), tp), +ft: {Nt.Nat.fits(tp) == True{} : Bool}, +rd: Ag.Reads(ds, Nt.State.flat(u)), +in: A.Dir.in(ds, Ws5(Nt.State.flat(u))), +low: Wa.Low(Ws5(Nt.State.flat(u)), Nt.Flat.pages(Nt.State.flat(u)), max), +mt: As.Moves(u, Placed(u, Nt.State.flat(u))),
  up: @+v: Nt.State -> @+w: Nt.State -> @+r: Nt.Res -> {Mk.Clear.run(q, A.Dir.end(ds), Nat.add(Need(A.Dir.end(ds)), A.Dir.end(ds)), Placed(u, Nt.State.flat(u)), fs) == Nt.Res.ret{Nt.Wd.num{0n}, v} : Nt.Res} -> Wa.Top.is(v, tp) -> {Mk.Scan.run(q, 2n+o, tp, A.Dir.end(ds), v, fs) == Nt.Res.ret{Nt.Wd.num{0n}, w} : Nt.Res} -> {Wa.Walk.run(q, 8n, 8n, A.Dir.end(ds), 0n, 0n, w, fs) == r : Nt.Res} -> {x == r : Nt.Res},
  h: Marked(q, o, A.Dir.end(ds), tp, us, Placed(u, Nt.State.flat(u)), Ws5(Nt.State.flat(u)), Nt.Flat.pages(Nt.State.flat(u)), fs)) -> Tidied(d0, vs, o, tp, max, s, x):
  (+ps, (+v, (+w, (+ns, (+cl, (+sc, (+mv, (+sw, (fl, (out, (bits, (wd, noted)))))))))))) = h
  +t2 = Placed(u, Nt.State.flat(u))
  +uw = {Ah.shift.trans(o, tp, u, t2, w, Ah.shift.of(o, tp, u, t2, mt), sw) : Ah.Shift(o, tp, u, w)}
  sweep.walk(y, z, q, o, tp, max, d0, ds, vs, us, ns, s, Nt.State.flat(u), ps, w, x, fs, fw, fz, ot, ft, sizes, Ah.shift.trans(o, tp, s, u, w, sh, uw), fl, top.shift(o, u, w, tp, uw, tt), rd, in, low, out, bits, tops, noted, wd, +r => e => up(v, w, r, cl, top.moves(u, v, tp, As.moves.trans(u, t2, v, mt, mv), tt), sc, e))

# from the state u on, which has room for the marks
def sweep.marks(+y: Rt.Layout, +z: Nat, +q: Nat, +o: Nat, +tp: Nat, +pages: Nat, +max: Nat, +d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +us: List<&2, Nt.Wd>, +s: Nt.State, +u: Nt.State, +x: Nt.Res, +fs: List<&2, Nt.Fun>, found: Sweep.found(y, z, fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +flat: A.Flat.is(Nt.State.flat(u), ds, max), +sizes: Sizes(ds, Nt.State.flat(u), q), +tops: He.Tops(d0, ds, vs, us), +ready: Marks.ready(q, o, tp, pages, us, u), +sh: Ah.Shift(o, tp, s, u), +tt: Wa.Top.is(u, tp),
  +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +ot: Sp.Le(Rt.Layout.old(y), tp), +ft: {Nt.Nat.fits(tp) == True{} : Bool},
  up: @+v: Nt.State -> @+w: Nt.State -> @+r: Nt.Res -> {Mk.Clear.run(q, A.Dir.end(ds), Nat.add(Need(A.Dir.end(ds)), A.Dir.end(ds)), Placed(u, Nt.State.flat(u)), fs) == Nt.Res.ret{Nt.Wd.num{0n}, v} : Nt.Res} -> Wa.Top.is(v, tp) -> {Mk.Scan.run(q, 2n+o, tp, A.Dir.end(ds), v, fs) == Nt.Res.ret{Nt.Wd.num{0n}, w} : Nt.Res} -> {Wa.Walk.run(q, 8n, 8n, A.Dir.end(ds), 0n, 0n, w, fs) == r : Nt.Res} -> {x == r : Nt.Res}) -> Tidied(d0, vs, o, tp, max, s, x):
  (_, (_, (_, (fc, (fsc, fw))))) = found
  (+room, (+c, +hq0)) = sizes
  +f = Nt.State.flat(u)
  +e = A.Dir.end(ds)
  +t2 = Placed(u, f)
  +pg = Nt.Flat.pages(f)
  +is3 = {two.empty(f, ds, max, flat) : A.Flat.is(Nt.Wd.flat{Ws3(f), pg}, ds, max)}
  +in = {dir.five(f, ds, dir.of(Nt.Wd.flat{Ws3(f), pg}, ds, max, is3)) : A.Dir.in(ds, Ws5(f))}
  +rd = {Ag.flat.reads(ds, f, max, c, flat) : Ag.Reads(ds, f)}
  +mt = placed.moves(u, f)
  +ge = {need.steps(Mk.Group(e), e, group.le(e)) : Sp.Le(1n+Need(e), 4n+Nat.add(e, e))}
  +nq = {K.le.trans(1n+Need(e), 4n+Nat.add(e, e), q, ge, hq0) : Sp.Le(1n+Need(e), q)}
  +mk = marked.clear(d0, ds, vs, us, q, o, tp, pages, max, f, u, t2, fs, fsc, hm, flat, rd, in, sizes, tops, ready, mt,
    clear.at(Need(e), q, Nat.sub(q, 1n+Need(e)), fuel(Need(e), q, nq), e, t2, Ws5(f), pg, fs, fc, Ao.flat.with(Agp.Named.s(u, f, 0n, 0n), Nt.Wd.flat{Ws5(f), pg}), cap.mul(Sp.Pages.most(), f, c), room))
  sweep.end(y, z, q, o, tp, max, d0, ds, vs, us, s, u, x, fs, fw, sizes, tops, sh, tt, fz, ot, ft, rd, in, low.five(f, ds, max, is3), mt, up, mk)

def firsts.is(+vs: List<&2, Nt.Wd>, +o: Nat, +tp: Nat, +pages: Nat, +max: Nat, +ds: List<&2, A.Blk>, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +z: Nat, +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, h: He.Heaps(vs, o, tp, pages, max, ds, s)) -> He.Heaps(vs, o, tp, pages, max, ds, First(s, ws, pg, z)):
  (same, (ey, (ep, (em, is0)))) = h
  +n = M.len(vs)
  +f1 = {Nt.Wd.flat{Nt.Flat.sets(ws, 4n, Nt.Wd.num{Ft.Words(z)}), pg} : Nt.Wd}
  +s1 = First(s, ws, pg, z)
  +sh = {Ah.shift.of(o, tp, s, s1, As.moves.with(s, f1)) : Ah.Shift(o, tp, s, s1)}
  (Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(n, Sp.State.mem(s1), 2n+o), Hp.Mem.words(n, Sp.State.mem(s), 2n+o), vs, Ah.with.words(n, s, f1, o), same), (ey, (Equal.trans(Nat, Ah.State.pages(s1), Ah.State.pages(s), pages, Ah.shift.pages(o, tp, s, s1, sh), ep), (Equal.trans(Nat, Sp.State.max(s1), Sp.State.max(s), max, Ah.shift.max(o, tp, s, s1, sh), em),
    (%Equal.sym(Nt.Wd, Nt.State.flat(s1), f1, Ao.flat.with(s, f1)) : A.Flat.is(_, ds, max); four.is(ws, pg, z, ds, max, fz, (%hf : A.Flat.is(_, ds, max); is0)))))))

def ready.moves(+q: Nat, +o: Nat, +tp: Nat, +pages: Nat, +us: List<&2, Nt.Wd>, +t: Nt.State, +u: Nt.State, +mv: As.Moves(t, u), h: Marks.ready(q, o, tp, pages, us, t)) -> Marks.ready(q, o, tp, pages, us, u):
  (same, (ey, (ep, more))) = h
  +n = M.len(us)
  (Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(n, Sp.State.mem(u), 2n+o), Hp.Mem.words(n, Sp.State.mem(t), 2n+o), us, Ah.moves.words(n, t, u, o, mv), same), (ey, (Equal.trans(Nat, Ah.State.pages(u), Ah.State.pages(t), pages, Ah.shift.pages(o, tp, t, u, Ah.shift.of(o, tp, t, u, mv)), ep), more)))

def ready.words(-q: Nat, +o: Nat, -tp: Nat, -pages: Nat, +us: List<&2, Nt.Wd>, +u: Nt.State, h: Marks.ready(q, o, tp, pages, us, u)) -> {Hp.Mem.words(M.len(us), Sp.State.mem(u), 2n+o) == us : List<&2, Nt.Wd>}:
  (same, _) = h
  same

# the runs of the state t, in which each array of the words us is a newest version
def sweep.high(+y: Rt.Layout, +z: Nat, +q: Nat, +o: Nat, +tp: Nat, +pages: Nat, +max: Nat, +d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +us: List<&2, Nt.Wd>, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +t: Nt.State, +fs: List<&2, Nt.Fun>, +found: Sweep.found(y, z, fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +steps: Sp.Le(Ac.Steps(max), q),
  +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +ot: Sp.Le(Rt.Layout.old(y), tp), +ft: {Nt.Nat.fits(tp) == True{} : Bool}, +eo: {2n+o == Rt.Layout.old(y) : Nat}, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +t8: Sp.Le(8n, Nat.mul(pg, Nt.Page.words())), +tt: Wa.Top.is(s, tp),
  +hl: {He.Heal.run(q, Rt.Layout.old(y), tp, First(s, ws, pg, z), fs) == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}, +i1: A.Is(Nt.Flat.ws(Nt.State.flat(t)), 0n, Nt.Wd.num{A.Dir.end(ds)}), +tops: He.Tops(d0, ds, vs, us), +ready: Marks.ready(q, o, tp, pages, us, t), +sh: Ah.Shift(o, tp, s, t),
  +et: Sp.Le(A.Dir.end(ds), A.Flat.end(Nt.State.flat(t))), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(t))), +nt: Sp.Le(Need(A.Dir.end(ds)), A.Flat.end(Nt.State.flat(t))), h: Ar.High.got(ds, max, Need(A.Dir.end(ds)), t, Ar.High.run(q, Need(A.Dir.end(ds)), t, fs))) -> Tidied(d0, vs, o, tp, max, s, Sweep.run(1n+q, s, fs)):
  match h:
    case Tuple{+w, Tuple{+u, Tuple{er, Tuple{+mv, Tuple{is0, Inl{no}}}}}}:
      +e = A.Dir.end(ds)
      +f = Nt.State.flat(t)
      (u, (ds, (us, (code.none(s, t, u, y, z, q, tp, e, ws, pg, f, fs, found, fz, hf, t8, tt, hl, {==}, K.le.trans(1n, e, A.Flat.end(f), K.le.trans(1n, 8n, e, {==}, Am.end.low(ds)), et), i1, Ft.below(e, A.Flat.end(f), c, et), Ft.below(Need(e), A.Flat.end(f), c, nt), (%no : {Ar.High.run(q, Need(e), t, fs) == Nt.Res.ret{_, u} : Nt.Res}; er)),
        (Ah.shift.trans(o, tp, s, t, u, sh, Ah.shift.of(o, tp, t, u, mv)), (is0, ((%Equal.sym(Nat, M.len(vs), M.len(us), tops.len(d0, ds, vs, us, tops)) : {Hp.Mem.words(_, Sp.State.mem(u), 2n+o) == us : List<&2, Nt.Wd>}; ready.words(q, o, tp, pages, us, u, ready.moves(q, o, tp, pages, us, t, u, mv, ready))), tops.sames(d0, ds, vs, us, tops))))))))
    case Tuple{+w, Tuple{+u, Tuple{er, Tuple{+mv, Tuple{+is0, Inr{Tuple{yes, room0}}}}}}}:
      +room = {room0 : Sp.Le(Nat.add(Need(A.Dir.end(ds)), A.Dir.end(ds)), A.Flat.end(Nt.State.flat(u)))}
      +e = A.Dir.end(ds)
      +f = Nt.State.flat(t)
      +f2 = Nt.State.flat(u)
      +c2 = {As.flat.cap(f2, ds, max, hm, is0) : Ft.Cap(Sp.Pages.most(), A.Flat.end(f2))}
      +et2 = {Ar.flat.end(f2, ds, max, is0) : Sp.Le(e, A.Flat.end(f2))}
      +hq = {L.lin([e, A.Flat.end(f2), Ad2.Most(max), q], L.P{L.C{4n}, L.P{L.V{0n}, L.V{0n}}}, L.V{3n}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{1n}, L.V{2n}}, L.F{L.V{0n}, L.V{1n}}, L.F{L.V{1n}, L.V{2n}}, L.F{L.P{L.V{2n}, L.P{L.V{2n}, L.C{8n}}}, L.V{3n}}], (et2, (Ad2.end.most(f2, ds, max, is0), (et2, (Ad2.end.most(f2, ds, max, is0), (steps, Unit{}))))), {==}) : Sp.Le(4n+Nat.add(e, e), q)}
      +hi = {(%yes : {Ar.High.run(q, Need(e), t, fs) == Nt.Res.ret{_, u} : Nt.Res}; er) : {Ar.High.run(q, Need(e), t, fs) == Nt.Res.ret{Nt.Wd.num{e}, u} : Nt.Res}}
      +su = {Ah.shift.trans(o, tp, s, t, u, sh, Ah.shift.of(o, tp, t, u, mv)) : Ah.Shift(o, tp, s, u)}
      sweep.marks(y, z, q, o, tp, pages, max, d0, ds, vs, us, s, u, Sweep.run(1n+q, s, fs), fs, found, hm, is0, (room, (c2, hq)), tops, ready.moves(q, o, tp, pages, us, t, u, mv, ready), su, top.shift(o, s, u, tp, su, tt), fz, ot, ft,
        +v => +w2 => +r => cl => tv => sc => g => code.goes(s, t, u, v, w2, y, z, q, tp, e, ws, pg, f, f2, r, fs, found, fz, hf, t8, tt, hl, {==}, K.le.trans(1n, e, A.Flat.end(f), K.le.trans(1n, 8n, e, {==}, Am.end.low(ds)), et), i1, Ft.below(e, A.Flat.end(f), c, et), Ft.below(Need(e), A.Flat.end(f), c, nt), hi, {==}, K.le.trans(8n, e, A.Flat.end(f2), Am.end.low(ds), et2), Ft.below(Nat.add(Need(e), e), A.Flat.end(f2), c2, room),
          cl, tv, (%eo : {Mk.Scan.run(q, _, tp, e, v, fs) == Nt.Res.ret{Nt.Wd.num{0n}, w2} : Nt.Res}; sc), g))

def sweep.healed(+y: Rt.Layout, +z: Nat, +q: Nat, +o: Nat, +tp: Nat, +pages: Nat, +max: Nat, +ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>, +found: Sweep.found(y, z, fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +steps: Sp.Le(Ac.Steps(max), q), +hv: Sp.Le(1n+M.len(vs), q), +pp: Sp.Le(pages, U32.to_nat(Sp.Pages.most())), +hy: Sp.Le(tp, Nat.mul(pages, Nt.Page.words())),
  +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +ot: Sp.Le(Rt.Layout.old(y), tp), +ft: {Nt.Nat.fits(tp) == True{} : Bool}, +eo: {2n+o == Rt.Layout.old(y) : Nat}, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +i0: A.Is(ws, 0n, Nt.Wd.num{A.Dir.end(ds)}), +t8: Sp.Le(8n, Nat.mul(pg, Nt.Page.words())), +tt: Wa.Top.is(s, tp), +fh: Ar.High.found(fs), +ey: {Nat.add(M.len(vs), 2n+o) == tp : Nat}, +ep: {Ah.State.pages(First(s, ws, pg, z)) == pages : Nat}, +em: {Sp.State.max(First(s, ws, pg, z)) == max : Nat},
  h: He.Healed(ds, ds, vs, o, tp, max, First(s, ws, pg, z), He.Heal.run(q, 2n+o, tp, First(s, ws, pg, z), fs))) -> Tidied(ds, vs, o, tp, max, s, Sweep.run(1n+q, s, fs)):
  match h:
    case Tuple{+t, Tuple{+es, Tuple{+us, Tuple{Tuple{+sh, Tuple{+is1, st}}, Tuple{+wd, Inr{Tuple{er, sames}}}}}}}:
      +s1 = First(s, ws, pg, z)
      +f1 = {Nt.Wd.flat{Nt.Flat.sets(ws, 4n, Nt.Wd.num{Ft.Words(z)}), pg} : Nt.Wd}
      (t, (es, (us, (code.full(s, t, y, z, q, tp, ws, pg, fs, found, fz, hf, t8, tt, (%eo : {He.Heal.run(q, _, tp, s1, fs) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}; er)), (Ah.shift.trans(o, tp, s, s1, t, Ah.shift.of(o, tp, s, s1, As.moves.with(s, f1)), sh), (is1, (wd, sames)))))))
    case Tuple{+t, Tuple{+es, Tuple{+us, Tuple{Tuple{+sh, Tuple{+is1, st}}, Tuple{+wd, Inl{Tuple{er, Tuple{+tops, gr}}}}}}}}:
      +s1 = First(s, ws, pg, z)
      +f1 = {Nt.Wd.flat{Nt.Flat.sets(ws, 4n, Nt.Wd.num{Ft.Words(z)}), pg} : Nt.Wd}
      +f = Nt.State.flat(t)
      +e = A.Dir.end(es)
      +en = {tops.len(ds, es, vs, us, tops) : {M.len(vs) == M.len(us) : Nat}}
      +c = {As.flat.cap(f, es, max, hm, is1) : Ft.Cap(Sp.Pages.most(), A.Flat.end(f))}
      +et = {Ar.flat.end(f, es, max, is1) : Sp.Le(e, A.Flat.end(f))}
      +nt = {K.le.trans(Need(e), e, A.Flat.end(f), need.le(e, Am.end.low(es)), et) : Sp.Le(Need(e), A.Flat.end(f))}
      +i1 = {(%Equal.sym(Nt.Wd, Nt.State.flat(s1), f1, Ao.flat.with(s, f1)) : A.Is(Nt.Flat.ws(_), 0n, Nt.Wd.num{A.Dir.end(ds)}); Am.is.out([Am.Put{4n, Nt.Wd.num{Ft.Words(z)}}], ws, 0n, 1n, 0n, Nt.Wd.num{A.Dir.end(ds)}, {==}, {==}, (Inr{{==}}, Unit{}), i0)) : A.Is(Nt.Flat.ws(Nt.State.flat(s1)), 0n, Nt.Wd.num{A.Dir.end(ds)})}
      +xx = {K.le.trans(1n+max, 1n+Ad2.Most(max), q, Ac.max.most(max), L.lin([Ad2.Most(max), q], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.V{0n}, L.P{L.V{0n}, L.C{8n}}}, L.V{1n}}], (steps, Unit{}), {==})) : Sp.Le(1n+max, q)}
      sweep.high(y, z, q, o, tp, pages, max, ds, es, vs, us, s, ws, pg, t, fs, found, hm, steps, fz, ot, ft, eo, hf, t8, tt, (%eo : {He.Heal.run(q, _, tp, s1, fs) == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}; er), ends.some(s1, t, ds, es, i1, gr, ends.of(es, f, max, is1)), tops,
        ((%en : {Hp.Mem.words(_, Sp.State.mem(t), 2n+o) == us : List<&2, Nt.Wd>}; wd), ((%en : {Nat.add(_, 2n+o) == tp : Nat}; ey), (Equal.trans(Nat, Ah.State.pages(t), Ah.State.pages(s1), pages, Ah.shift.pages(o, tp, s1, t, sh), ep), (Ft.cap.of(Sp.Pages.most(), pages, pp), (hy, (%en : Sp.Le(1n+_, q); hv)))))),
        Ah.shift.trans(o, tp, s, s1, t, Ah.shift.of(o, tp, s, s1, As.moves.with(s, f1)), sh), et, c, nt,
        Ar.high.run(q, Need(e), es, max, fs, fh, hm, need.ask(Need(e), A.Flat.end(f), c, nt), t, f, {==}, Equal.trans(Nat, Sp.State.max(t), Sp.State.max(s1), max, Ah.shift.max(o, tp, s1, t, sh), em), is1, K.le.trans(1n+max, q, Nat.add(q, Nt.Flat.pages(f)), xx, K.le.add(q, Nt.Flat.pages(f)))))

def heaps.top(-vs: List<&2, Nt.Wd>, -o: Nat, -tp: Nat, -pages: Nat, +max: Nat, +ds: List<&2, A.Blk>, +s: Nt.State, h: He.Heaps(vs, o, tp, pages, max, ds, s)) -> Sp.Le(8n, A.Flat.end(Nt.State.flat(s))):
  (_, (_, (_, (_, is0)))) = h
  K.le.trans(8n, A.Dir.end(ds), A.Flat.end(Nt.State.flat(s)), Am.end.low(ds), Ar.flat.end(Nt.State.flat(s), ds, max, is0))

def heaps.old(+vs: List<&2, Nt.Wd>, +o: Nat, -tp: Nat, -pages: Nat, -max: Nat, -ds: List<&2, A.Blk>, -s: Nt.State, +old: Nat, +eo: {2n+o == old : Nat}, h: He.Heaps(vs, o, tp, pages, max, ds, s)) -> Sp.Le(old, tp):
  (_, (ey, _)) = h
  %ey : Sp.Le(old, _)
  %eo : Sp.Le(_, Nat.add(M.len(vs), 2n+o))
  L.le.up(M.len(vs), 2n+o)

def heaps.len(-vs: List<&2, Nt.Wd>, -o: Nat, -tp: Nat, -pages: Nat, -max: Nat, -ds: List<&2, A.Blk>, -s: Nt.State, h: He.Heaps(vs, o, tp, pages, max, ds, s)) -> {Nat.add(M.len(vs), 2n+o) == tp : Nat}:
  (_, (a, _)) = h
  a

def heaps.pages(-vs: List<&2, Nt.Wd>, -o: Nat, -tp: Nat, -pages: Nat, -max: Nat, -ds: List<&2, A.Blk>, -s: Nt.State, h: He.Heaps(vs, o, tp, pages, max, ds, s)) -> {Ah.State.pages(s) == pages : Nat}:
  (_, (_, (a, _))) = h
  a

def heaps.max(-vs: List<&2, Nt.Wd>, -o: Nat, -tp: Nat, -pages: Nat, -max: Nat, -ds: List<&2, A.Blk>, -s: Nt.State, h: He.Heaps(vs, o, tp, pages, max, ds, s)) -> {Sp.State.max(s) == max : Nat}:
  (_, (_, (_, (a, _)))) = h
  a

def found.high(-y: Rt.Layout, -z: Nat, -fs: List<&2, Nt.Fun>, h: Sweep.found(y, z, fs)) -> Ar.High.found(fs):
  (_, (_, (a, _))) = h
  a

# LAW: a sweep frees blocks, and the words vs stand for the same after it
def sweep.run(+y: Rt.Layout, +z: Nat, +q: Nat, +o: Nat, +tp: Nat, +pages: Nat, +max: Nat, +ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>, +found: Sweep.found(y, z, fs), sure: Sure(y, z, q, o, tp, pages, max, ds, vs, s, ws, pg)) -> Tidied(ds, vs, o, tp, max, s, Sweep.run(1n+q, s, fs)):
  ((+hf, (+i0, (+heaps, fines))), ((+hm, (+pp, (+hy, (+tt, eo0)))), (+fz, hq0))) = sure
  +hq = {hq0 : Sp.Le(Nat.add(M.len(vs), 1n+Ac.Steps(max)), q)}
  +eo = {eo0 : {2n+o == Rt.Layout.old(y) : Nat}}
  +n = M.len(vs)
  +hv = {L.lin([n, Ac.Steps(max), q], L.P{L.C{1n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}}], (hq, Unit{}), {==}) : Sp.Le(1n+n, q)}
  +j = Nat.sub(q, 1n+n)
  +ej = {fuel(n, q, hv) : {Nat.add(n, 1n+j) == q : Nat}}
  +cy = {Ft.cap.of(Sp.Pages.most(), pages, pp) : Ft.Cap(Sp.Pages.most(), Nat.mul(pages, Nt.Page.words()))}
  +h1 = {firsts.is(vs, o, tp, pages, max, ds, s, ws, pg, z, fz, hf, heaps) : He.Heaps(vs, o, tp, pages, max, ds, First(s, ws, pg, z))}
  sweep.healed(y, z, q, o, tp, pages, max, ds, vs, s, ws, pg, fs, found, hm, L.lin([n, Ac.Steps(max), q], L.V{1n}, L.V{2n}, [L.F{L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}}], (hq, Unit{}), {==}), hv, pp, hy, fz, heaps.old(vs, o, tp, pages, max, ds, s, Rt.Layout.old(y), eo, heaps), Ft.below(tp, Nat.mul(pages, Nt.Page.words()), cy, hy), eo, hf, i0, (%hf : Sp.Le(8n, A.Flat.end(_)); heaps.top(vs, o, tp, pages, max, ds, s, heaps)), tt, found.high(y, z, fs, found), heaps.len(vs, o, tp, pages, max, ds, First(s, ws, pg, z), h1), heaps.pages(vs, o, tp, pages, max, ds, First(s, ws, pg, z), h1), heaps.max(vs, o, tp, pages, max, ds, First(s, ws, pg, z), h1),
    heal.at(vs, ds, q, j, ej, o, tp, pages, max, First(s, ws, pg, z), fs, L.fst(He.Heal.found(fs), Sp.And(Ar.High.found(fs), Sp.And(Mk.Clear.found(fs), Sp.And(Mk.Scan.found(fs), Wa.Walk.found(y, z, fs)))), L.snd({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.sweep()}) == Some{Rt.Fun.tidy.sweep(y, z)} : Maybe<&2, Nt.Fun>}, Sp.And(He.Heal.found(fs), Sp.And(Ar.High.found(fs), Sp.And(Mk.Clear.found(fs), Sp.And(Mk.Scan.found(fs), Wa.Walk.found(y, z, fs))))), found)), hm, cy, hy,
      L.lin([n, Ac.Steps(max), q, j], L.V{1n}, L.V{3n}, [L.F{L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}}, L.F{L.V{2n}, L.P{L.V{0n}, L.P{L.C{1n}, L.V{3n}}}}], (hq, (L.eq.le(q, Nat.add(n, 1n+j), ej), Unit{})), {==}), fines, h1))
