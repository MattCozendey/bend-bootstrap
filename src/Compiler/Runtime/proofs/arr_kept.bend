# arrays: the trees that flat arrays stand for, after a collection
# ================================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ./gc_fits.bend as Ft
import ./arr_spec.bend as A
import ./arr_state.bend as As
import ./arr_look.bend as Al
import ./arr_get.bend as Ag
import ./arr_dir.bend as Ad
import ./arr_sweep.bend as Sw
import ./gc_kept.bend as Ke

# no leaf of the tree is a word of an array: the trees of Select's values have none
def Pure(x: Sp.Tree) -> Data:
  match x:
    case Sp.Tree.leaf{+w}:
      {Sp.Wd.is_arr(w) == False{} : Bool}
    case Sp.Tree.nil{}:
      Unit
    case Sp.Tree.con{y, rest}:
      Sp.And(Pure(y), Pure(rest))
    case Sp.Tree.cell{_, _, xs}:
      Pure(xs)

# An address names one version
# ----------------------------

def See(+x: A.Blk, +b: Nat, +t: A.Sh, +a: Nat, +ea: List<&2, A.Row()>) -> Data:
  Sp.And({A.Blk.sh(x) == t : A.Sh}, {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>})

def see.same(+x: A.Blk, +b: Nat, +t: A.Sh, +u: A.Sh, +a: Nat, +ea: List<&2, A.Row()>, +eb: List<&2, A.Row()>, h: See(x, b, t, a, ea), g: See(x, b, u, a, eb)) -> Sp.And({t == u : A.Sh}, {ea == eb : List<&2, A.Row()>}):
  (s, i) = h
  (r, j) = g
  (Equal.trans(A.Sh, t, A.Blk.sh(x), u, Equal.sym(A.Sh, A.Blk.sh(x), t, s), r),
    K.some.inj(List<&2, A.Row()>, ea, eb, Equal.trans(Maybe<&2, List<&2, A.Row()>>, Some{ea}, A.Blk.at(x, b, a), Some{eb}, Equal.sym(Maybe<&2, List<&2, A.Row()>>, A.Blk.at(x, b, a), Some{ea}, i), j)))

def never(a: Nat, h: Sp.Le(1n+a, a)) -> Empty:
  match a:
    case 0n:
      K.ff(Empty, h)
    case 1n+(+p):
      never(p, h)

# a block with a version has words
def see.size(x: A.Blk, +b: Nat, +a: Nat, +ea: List<&2, A.Row()>, at: {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}) -> Sp.Le(1n+b, Nat.add(A.Blk.size(x), b)):
  match x at:
    case A.Blk{+u, +k, +es, +us} _:
      L.le.up(2n+Nat.mul(Nt.Flat.size(k), A.Sh.r(u)), b)
    case A.Gap{+n} e:
      K.none.some(List<&2, A.Row()>, Sp.Le(1n+b, Nat.add(A.Blk.size(A.Gap{n}), b)), ea, e)
    case A.Log{+n, +vs} e:
      K.none.some(List<&2, A.Row()>, Sp.Le(1n+b, Nat.add(A.Blk.size(A.Log{n, vs}), b)), ea, e)

def Out(+t: A.Sh, +u: A.Sh, +ea: List<&2, A.Row()>, +eb: List<&2, A.Row()>) -> Data:
  Sp.And({t == u : A.Sh}, {ea == eb : List<&2, A.Row()>})

def sees.one(+x: A.Blk, +y: A.Blk, +b: Nat, +c: Nat, +t: A.Sh, +u: A.Sh, +a: Nat, +ea: List<&2, A.Row()>, +eb: List<&2, A.Row()>, +h: See(x, b, t, a, ea), +g: See(y, c, u, a, eb), +bc: {b == c : Nat},
  o: Sp.Alt(Sp.And({b == c : Nat}, {x == y : A.Blk}), Sp.Alt(Sp.Le(Nat.add(A.Blk.size(x), b), c), Sp.Le(Nat.add(A.Blk.size(y), c), b)))) -> Out(t, u, ea, eb):
  match o:
    case Inl{Tuple{_, e0}}:
      +e = {e0 : {x == y : A.Blk}}
      see.same(x, b, t, u, a, ea, eb, h, (%Equal.sym(Nat, b, c, bc) : See(x, _, u, a, eb); %Equal.sym(A.Blk, x, y, e) : See(_, c, u, a, eb); g))
    case Inr{Inl{l}}:
      Empty.absurd(Out(t, u, ea, eb), never(b, K.le.trans(1n+b, Nat.add(A.Blk.size(x), b), b, see.size(x, b, a, ea, K.p2.snd({A.Blk.sh(x) == t : A.Sh}, {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}, h)),
        (%Equal.sym(Nat, b, c, bc) : Sp.Le(Nat.add(A.Blk.size(x), b), _); l))))
    case Inr{Inr{l}}:
      Empty.absurd(Out(t, u, ea, eb), never(c, K.le.trans(1n+c, Nat.add(A.Blk.size(y), c), c, see.size(y, c, a, eb, K.p2.snd({A.Blk.sh(y) == u : A.Sh}, {A.Blk.at(y, c, a) == Some{eb} : Maybe<&2, List<&2, A.Row()>>}, g)),
        (%bc : Sp.Le(Nat.add(A.Blk.size(y), c), _); l))))

def sees.word(+ds: List<&2, A.Blk>, +f: Nt.Wd, +rd: Ag.Reads(ds, f), +in: A.Dir.in(ds, Nt.Flat.ws(f)), +x: A.Blk, +b: Nat, +t: A.Sh, +a: Nat, +ea: List<&2, A.Row()>, +has: A.Dir.has(ds, b, x), h: See(x, b, t, a, ea)) -> A.Is(Nt.Flat.ws(f), a, A.Sh.wd(t, b)):
  (sh, at) = h
  K.p2.fst(A.Is(Nt.Flat.ws(f), a, A.Sh.wd(t, b)), Al.Held(ds, a, 1n), Ag.blk.word(x, ds, Nt.Flat.ws(f), in, a, t, b, ea, Ag.reads.linked(ds, f, b, x, rd, has), has, Al.dir.block(ds, Nt.Flat.ws(f), b, x, in, has), sh, at))

def sees.same(+ds: List<&2, A.Blk>, +f: Nt.Wd, +rd: Ag.Reads(ds, f), +in: A.Dir.in(ds, Nt.Flat.ws(f)), +a: Nat, +t: A.Sh, +u: A.Sh, +ea: List<&2, A.Row()>, +eb: List<&2, A.Row()>, h: A.Dir.sees(ds, a, t, ea), g: A.Dir.sees(ds, a, u, eb)) -> Out(t, u, ea, eb):
  (+b, (+x, (+hx, +sx))) = h
  (+c, (+y, (+hy, +sy))) = g
  +ws = Nt.Flat.ws(f)
  sees.one(x, y, b, c, t, u, a, ea, eb, sx, sy, Sw.sh.same(t, u, b, c, A.At(ws, a), sees.word(ds, f, rd, in, x, b, t, a, ea, hx, sx), sees.word(ds, f, rd, in, y, c, u, a, eb, hy, sy)), Ad.apart(ds, b, x, c, y, hx, hy))

# LAW: the word of an array stands for one tree
def arr.same(+ds: List<&2, A.Blk>, +f: Nt.Wd, +rd: Ag.Reads(ds, f), +in: A.Dir.in(ds, Nt.Flat.ws(f)), +a: Nat, +s: Nat, +k: Nat, +y: Sp.Tree, +z: Sp.Tree, h: A.Arr(ds, a, s, k, y), g: A.Arr(ds, a, s, k, z)) -> {y == z : Sp.Tree}:
  (+t, (+ea, (h1, (_, (_, ey))))) = h
  (+u, (+eb, (g1, (_, (_, ez))))) = g
  +o = {sees.same(ds, f, rd, in, a, t, u, ea, eb, h1, g1) : Out(t, u, ea, eb)}
  +et = {K.p2.fst({t == u : A.Sh}, {ea == eb : List<&2, A.Row()>}, o) : {t == u : A.Sh}}
  +ee = {K.p2.snd({t == u : A.Sh}, {ea == eb : List<&2, A.Row()>}, o) : {ea == eb : List<&2, A.Row()>}}
  Equal.trans(Sp.Tree, y, A.Els.tree(t, k, s, ea), z, ey, (%Equal.sym(A.Sh, t, u, et) : {A.Els.tree(_, k, s, ea) == z : Sp.Tree}; %Equal.sym(List<&2, A.Row()>, ea, eb, ee) : {A.Els.tree(u, k, s, _) == z : Sp.Tree};
    Equal.sym(Sp.Tree, z, A.Els.tree(u, k, s, eb), ez)))

# Trees
# -----

# a word that stands for a cell is one of an array
def Arr.of(+ds: List<&2, A.Blk>, +z: Sp.Tree, +w: Nt.Wd) -> Data:
  Hp.Ex(Nat, a => Hp.Ex(Nat, s => Hp.Ex(Nat, k => Hp.Ex(Bool, u => Sp.And({w == Nt.Wd.arr{a, s, k, u} : Nt.Wd}, A.Arr(ds, a, s, k, z))))))

def arr.of(+ds: List<&2, A.Blk>, +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, w: Nt.Wd, h: A.Rep(ds, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{w})) -> Arr.of(ds, Sp.Tree.cell{t, d, xs}, w):
  match w h:
    case Nt.Wd.arr{+a, +s, +k, +u} h0:
      (a, (s, (k, (u, ({==}, h0)))))
    case Nt.Wd.ptr{+w0, +w1, +w2, +uw1711} e0:
      Empty.absurd(Arr.of(ds, Sp.Tree.cell{t, d, xs}, Nt.Wd.ptr{w0, w1, w2, uw1711}), e0)
    case Nt.Wd.ctor{+w0} e0:
      Empty.absurd(Arr.of(ds, Sp.Tree.cell{t, d, xs}, Nt.Wd.ctor{w0}), e0)
    case Nt.Wd.odd{+w0} e0:
      Empty.absurd(Arr.of(ds, Sp.Tree.cell{t, d, xs}, Nt.Wd.odd{w0}), e0)
    case Nt.Wd.lab{+w0} e0:
      Empty.absurd(Arr.of(ds, Sp.Tree.cell{t, d, xs}, Nt.Wd.lab{w0}), e0)
    case Nt.Wd.rfl{} e0:
      Empty.absurd(Arr.of(ds, Sp.Tree.cell{t, d, xs}, Nt.Wd.rfl{}), e0)
    case Nt.Wd.opq{} e0:
      Empty.absurd(Arr.of(ds, Sp.Tree.cell{t, d, xs}, Nt.Wd.opq{}), e0)
    case Nt.Wd.nil{} e0:
      Empty.absurd(Arr.of(ds, Sp.Tree.cell{t, d, xs}, Nt.Wd.nil{}), e0)
    case Nt.Wd.nat{+w0} e0:
      Empty.absurd(Arr.of(ds, Sp.Tree.cell{t, d, xs}, Nt.Wd.nat{w0}), e0)
    case Nt.Wd.word{+w0, +w1} e0:
      Empty.absurd(Arr.of(ds, Sp.Tree.cell{t, d, xs}, Nt.Wd.word{w0, w1}), e0)
    case Nt.Wd.u32{+w0} e0:
      Empty.absurd(Arr.of(ds, Sp.Tree.cell{t, d, xs}, Nt.Wd.u32{w0}), e0)
    case Nt.Wd.fun{+w0} e0:
      Empty.absurd(Arr.of(ds, Sp.Tree.cell{t, d, xs}, Nt.Wd.fun{w0}), e0)
    case Nt.Wd.exp{+w0} e0:
      Empty.absurd(Arr.of(ds, Sp.Tree.cell{t, d, xs}, Nt.Wd.exp{w0}), e0)
    case Nt.Wd.none{} e0:
      Empty.absurd(Arr.of(ds, Sp.Tree.cell{t, d, xs}, Nt.Wd.none{}), e0)
    case Nt.Wd.hdr{+w0, +w1} e0:
      Empty.absurd(Arr.of(ds, Sp.Tree.cell{t, d, xs}, Nt.Wd.hdr{w0, w1}), e0)
    case Nt.Wd.fwd{+w0} e0:
      Empty.absurd(Arr.of(ds, Sp.Tree.cell{t, d, xs}, Nt.Wd.fwd{w0}), e0)
    case Nt.Wd.adr{+w0} e0:
      Empty.absurd(Arr.of(ds, Sp.Tree.cell{t, d, xs}, Nt.Wd.adr{w0}), e0)
    case Nt.Wd.num{+w0} e0:
      Empty.absurd(Arr.of(ds, Sp.Tree.cell{t, d, xs}, Nt.Wd.num{w0}), e0)
    case Nt.Wd.flat{+w0, +w1} e0:
      Empty.absurd(Arr.of(ds, Sp.Tree.cell{t, d, xs}, Nt.Wd.flat{w0, w1}), e0)
    case Nt.Wd.slot{+w0, +w1} e0:
      Empty.absurd(Arr.of(ds, Sp.Tree.cell{t, d, xs}, Nt.Wd.slot{w0, w1}), e0)
    case Nt.Wd.raw{+w0} e0:
      Empty.absurd(Arr.of(ds, Sp.Tree.cell{t, d, xs}, Nt.Wd.raw{w0}), e0)

def valid.arr(+ds: List<&2, A.Blk>, +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +w: Nt.Wd, h: Arr.of(ds, Sp.Tree.cell{t, d, xs}, w)) -> Ke.Fine(ds, w):
  (+a, (+s, (+k, (+u, (e, arr))))) = h
  Inr{(a, (s, (k, (u, (Sp.Tree.cell{t, d, xs}, (e, arr))))))}

def rep.valid(+ds: List<&2, A.Blk>, z: Sp.Tree, x: Sp.Tree, p: Pure(z), h: A.Rep(ds, z, x)) -> Ke.Valid(x, ds):
  match z x p h:
    case Sp.Tree.nil{} Sp.Tree.nil{} _ _:
      Unit{}
    case Sp.Tree.nil{} Sp.Tree.con{+x1, +xs} _ e0:
      Empty.absurd(Ke.Valid(Sp.Tree.con{x1, xs}, ds), e0)
    case Sp.Tree.nil{} Sp.Tree.leaf{+xw} _ e0:
      Empty.absurd(Ke.Valid(Sp.Tree.leaf{xw}, ds), e0)
    case Sp.Tree.nil{} Sp.Tree.cell{+xt, +xd, +xk} _ e0:
      Empty.absurd(Ke.Valid(Sp.Tree.cell{xt, xd, xk}, ds), e0)
    case Sp.Tree.con{+z1, +zs} Sp.Tree.nil{} _ e0:
      Empty.absurd(Ke.Valid(Sp.Tree.nil{}, ds), e0)
    case Sp.Tree.con{+z1, +zs} Sp.Tree.con{+x1, +xs} Tuple{p1, p2} Tuple{a, b}:
      (rep.valid(ds, z1, x1, p1, a), rep.valid(ds, zs, xs, p2, b))
    case Sp.Tree.con{+z1, +zs} Sp.Tree.leaf{+xw} _ e0:
      Empty.absurd(Ke.Valid(Sp.Tree.leaf{xw}, ds), e0)
    case Sp.Tree.con{+z1, +zs} Sp.Tree.cell{+xt, +xd, +xk} _ e0:
      Empty.absurd(Ke.Valid(Sp.Tree.cell{xt, xd, xk}, ds), e0)
    case Sp.Tree.leaf{+zw} Sp.Tree.nil{} _ e0:
      Empty.absurd(Ke.Valid(Sp.Tree.nil{}, ds), e0)
    case Sp.Tree.leaf{+zw} Sp.Tree.con{+x1, +xs} _ e0:
      Empty.absurd(Ke.Valid(Sp.Tree.con{x1, xs}, ds), e0)
    case Sp.Tree.leaf{+zw} Sp.Tree.leaf{+xw} p0 e:
      Inl{(%e : {Sp.Wd.is_arr(_) == False{} : Bool}; p0)}
    case Sp.Tree.leaf{+zw} Sp.Tree.cell{+xt, +xd, +xk} _ e0:
      Empty.absurd(Ke.Valid(Sp.Tree.cell{xt, xd, xk}, ds), e0)
    case Sp.Tree.cell{+zt, +zd, +zk} Sp.Tree.nil{} _ e0:
      Empty.absurd(Ke.Valid(Sp.Tree.nil{}, ds), e0)
    case Sp.Tree.cell{+zt, +zd, +zk} Sp.Tree.con{+x1, +xs} _ e0:
      Empty.absurd(Ke.Valid(Sp.Tree.con{x1, xs}, ds), e0)
    case Sp.Tree.cell{+zt, +zd, +zk} Sp.Tree.leaf{+xw} _ h0:
      valid.arr(ds, zt, zd, zk, xw, arr.of(ds, zt, zd, zk, xw, h0))
    case Sp.Tree.cell{+zt, +zd, +zk} Sp.Tree.cell{+xt, +xd, +xk} p0 Tuple{_, Tuple{_, c}}:
      rep.valid(ds, zk, xk, p0, c)

def Wd.at(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.arr{a, _, _, uw1712}:
      a
    case _:
      0n

def Wd.from(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.arr{_, s, _, uw1713}:
      s
    case _:
      0n

def Wd.size(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.arr{_, _, k, uw1714}:
      k
    case _:
      0n

# a leaf that is no array stays
def leaf.sims(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +v: Nt.Wd, +x: Nt.Wd, +w: Nt.Wd, +p: {Sp.Wd.is_arr(v) == False{} : Bool}, +e: {v == x : Nt.Wd}, h: Ke.Same(ds, es, x, w)) -> {v == w : Nt.Wd}:
  match h:
    case Inl{Tuple{_, g}}:
      Equal.trans(Nt.Wd, v, x, w, e, Equal.sym(Nt.Wd, w, x, g))
    case Inr{Tuple{+a, Tuple{+s, Tuple{+k, Tuple{+c, Tuple{+j, Tuple{_, Tuple{_, Tuple{+z, Tuple{ex, _}}}}}}}}}}:
      K.ft({v == w : Nt.Wd}, (%ex : {Sp.Wd.is_arr(_) == False{} : Bool}; %e : {Sp.Wd.is_arr(_) == False{} : Bool}; p))

def arr.sims.of(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +f: Nt.Wd, +rd: Ag.Reads(ds, f), +in: A.Dir.in(ds, Nt.Flat.ws(f)), +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +a: Nat, +s: Nat, +k: Nat, +u: Bool, +w: Nt.Wd, +arr: A.Arr(ds, a, s, k, Sp.Tree.cell{t, d, xs}), h: Ke.Same(ds, es, Nt.Wd.arr{a, s, k, u}, w)) -> A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{w}):
  match h:
    case Inl{Tuple{no, _}}:
      K.ft(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{w}), no)
    case Inr{Tuple{+a2, Tuple{+s2, Tuple{+k2, Tuple{+c, Tuple{+j, Tuple{+u1, Tuple{+u2, Tuple{+z, Tuple{+e, Tuple{ew, Tuple{g, new}}}}}}}}}}}}:
      +ea = {Equal.cong(Nt.Wd, Nat, v => Wd.at(v), Nt.Wd.arr{a, s, k, u}, Nt.Wd.arr{a2, s2, k2, u1}, e) : {a == a2 : Nat}}
      +es2 = {Equal.cong(Nt.Wd, Nat, v => Wd.from(v), Nt.Wd.arr{a, s, k, u}, Nt.Wd.arr{a2, s2, k2, u1}, e) : {s == s2 : Nat}}
      +ek = {Equal.cong(Nt.Wd, Nat, v => Wd.size(v), Nt.Wd.arr{a, s, k, u}, Nt.Wd.arr{a2, s2, k2, u1}, e) : {k == k2 : Nat}}
      %Equal.sym(Nt.Wd, w, Nt.Wd.arr{c, j, k2, u2}, ew) : A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{_})
      %arr.same(ds, f, rd, in, a, s, k, z, Sp.Tree.cell{t, d, xs}, (%Equal.sym(Nat, a, a2, ea) : A.Arr(ds, _, s, k, z); %Equal.sym(Nat, s, s2, es2) : A.Arr(ds, a2, _, k, z); %Equal.sym(Nat, k, k2, ek) : A.Arr(ds, a2, s2, _, z); g), arr) : A.Arr(es, c, j, k2, _)
      new

def arr.sims(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +f: Nt.Wd, +rd: Ag.Reads(ds, f), +in: A.Dir.in(ds, Nt.Flat.ws(f)), +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +v: Nt.Wd, +w: Nt.Wd, h: Arr.of(ds, Sp.Tree.cell{t, d, xs}, v), g: Ke.Same(ds, es, v, w)) -> A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{w}):
  (+a, (+s, (+k, (+u, (+e, +arr))))) = h
  arr.sims.of(ds, es, f, rd, in, t, d, xs, a, s, k, u, w, arr, (%e : Ke.Same(ds, es, _, w); g))

# LAW: what stands for a tree without arrays in it still does after a collection
def rep.sims(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +f: Nt.Wd, +rd: Ag.Reads(ds, f), +in: A.Dir.in(ds, Nt.Flat.ws(f)), z: Sp.Tree, x: Sp.Tree, y: Sp.Tree, p: Pure(z), h: A.Rep(ds, z, x), g: Ke.Sims(x, y, ds, es)) -> A.Rep(es, z, y):
  match z x y p h g:
    case Sp.Tree.nil{} Sp.Tree.nil{} Sp.Tree.nil{} _ _ _:
      Unit{}
    case Sp.Tree.nil{} Sp.Tree.nil{} Sp.Tree.con{+y1, +ys} _ _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.nil{}, Sp.Tree.con{y1, ys}), e0)
    case Sp.Tree.nil{} Sp.Tree.nil{} Sp.Tree.leaf{+yw} _ _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.nil{}, Sp.Tree.leaf{yw}), e0)
    case Sp.Tree.nil{} Sp.Tree.nil{} Sp.Tree.cell{+yt, +yd, +yk} _ _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.nil{}, Sp.Tree.cell{yt, yd, yk}), e0)
    case Sp.Tree.nil{} Sp.Tree.con{+x1, +xs} Sp.Tree.nil{} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.nil{}, Sp.Tree.nil{}), e0)
    case Sp.Tree.nil{} Sp.Tree.con{+x1, +xs} Sp.Tree.con{+y1, +ys} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.nil{}, Sp.Tree.con{y1, ys}), e0)
    case Sp.Tree.nil{} Sp.Tree.con{+x1, +xs} Sp.Tree.leaf{+yw} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.nil{}, Sp.Tree.leaf{yw}), e0)
    case Sp.Tree.nil{} Sp.Tree.con{+x1, +xs} Sp.Tree.cell{+yt, +yd, +yk} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.nil{}, Sp.Tree.cell{yt, yd, yk}), e0)
    case Sp.Tree.nil{} Sp.Tree.leaf{+xw} Sp.Tree.nil{} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.nil{}, Sp.Tree.nil{}), e0)
    case Sp.Tree.nil{} Sp.Tree.leaf{+xw} Sp.Tree.con{+y1, +ys} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.nil{}, Sp.Tree.con{y1, ys}), e0)
    case Sp.Tree.nil{} Sp.Tree.leaf{+xw} Sp.Tree.leaf{+yw} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.nil{}, Sp.Tree.leaf{yw}), e0)
    case Sp.Tree.nil{} Sp.Tree.leaf{+xw} Sp.Tree.cell{+yt, +yd, +yk} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.nil{}, Sp.Tree.cell{yt, yd, yk}), e0)
    case Sp.Tree.nil{} Sp.Tree.cell{+xt, +xd, +xk} Sp.Tree.nil{} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.nil{}, Sp.Tree.nil{}), e0)
    case Sp.Tree.nil{} Sp.Tree.cell{+xt, +xd, +xk} Sp.Tree.con{+y1, +ys} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.nil{}, Sp.Tree.con{y1, ys}), e0)
    case Sp.Tree.nil{} Sp.Tree.cell{+xt, +xd, +xk} Sp.Tree.leaf{+yw} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.nil{}, Sp.Tree.leaf{yw}), e0)
    case Sp.Tree.nil{} Sp.Tree.cell{+xt, +xd, +xk} Sp.Tree.cell{+yt, +yd, +yk} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.nil{}, Sp.Tree.cell{yt, yd, yk}), e0)
    case Sp.Tree.con{+z1, +zs} Sp.Tree.nil{} Sp.Tree.nil{} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.con{z1, zs}, Sp.Tree.nil{}), e0)
    case Sp.Tree.con{+z1, +zs} Sp.Tree.nil{} Sp.Tree.con{+y1, +ys} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.con{z1, zs}, Sp.Tree.con{y1, ys}), e0)
    case Sp.Tree.con{+z1, +zs} Sp.Tree.nil{} Sp.Tree.leaf{+yw} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.con{z1, zs}, Sp.Tree.leaf{yw}), e0)
    case Sp.Tree.con{+z1, +zs} Sp.Tree.nil{} Sp.Tree.cell{+yt, +yd, +yk} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.con{z1, zs}, Sp.Tree.cell{yt, yd, yk}), e0)
    case Sp.Tree.con{+z1, +zs} Sp.Tree.con{+x1, +xs} Sp.Tree.nil{} _ _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.con{z1, zs}, Sp.Tree.nil{}), e0)
    case Sp.Tree.con{+z1, +zs} Sp.Tree.con{+x1, +xs} Sp.Tree.con{+y1, +ys} Tuple{p1, p2} Tuple{a, b} Tuple{c, d}:
      (rep.sims(ds, es, f, rd, in, z1, x1, y1, p1, a, c), rep.sims(ds, es, f, rd, in, zs, xs, ys, p2, b, d))
    case Sp.Tree.con{+z1, +zs} Sp.Tree.con{+x1, +xs} Sp.Tree.leaf{+yw} _ _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.con{z1, zs}, Sp.Tree.leaf{yw}), e0)
    case Sp.Tree.con{+z1, +zs} Sp.Tree.con{+x1, +xs} Sp.Tree.cell{+yt, +yd, +yk} _ _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.con{z1, zs}, Sp.Tree.cell{yt, yd, yk}), e0)
    case Sp.Tree.con{+z1, +zs} Sp.Tree.leaf{+xw} Sp.Tree.nil{} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.con{z1, zs}, Sp.Tree.nil{}), e0)
    case Sp.Tree.con{+z1, +zs} Sp.Tree.leaf{+xw} Sp.Tree.con{+y1, +ys} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.con{z1, zs}, Sp.Tree.con{y1, ys}), e0)
    case Sp.Tree.con{+z1, +zs} Sp.Tree.leaf{+xw} Sp.Tree.leaf{+yw} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.con{z1, zs}, Sp.Tree.leaf{yw}), e0)
    case Sp.Tree.con{+z1, +zs} Sp.Tree.leaf{+xw} Sp.Tree.cell{+yt, +yd, +yk} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.con{z1, zs}, Sp.Tree.cell{yt, yd, yk}), e0)
    case Sp.Tree.con{+z1, +zs} Sp.Tree.cell{+xt, +xd, +xk} Sp.Tree.nil{} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.con{z1, zs}, Sp.Tree.nil{}), e0)
    case Sp.Tree.con{+z1, +zs} Sp.Tree.cell{+xt, +xd, +xk} Sp.Tree.con{+y1, +ys} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.con{z1, zs}, Sp.Tree.con{y1, ys}), e0)
    case Sp.Tree.con{+z1, +zs} Sp.Tree.cell{+xt, +xd, +xk} Sp.Tree.leaf{+yw} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.con{z1, zs}, Sp.Tree.leaf{yw}), e0)
    case Sp.Tree.con{+z1, +zs} Sp.Tree.cell{+xt, +xd, +xk} Sp.Tree.cell{+yt, +yd, +yk} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.con{z1, zs}, Sp.Tree.cell{yt, yd, yk}), e0)
    case Sp.Tree.leaf{+zw} Sp.Tree.nil{} Sp.Tree.nil{} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.leaf{zw}, Sp.Tree.nil{}), e0)
    case Sp.Tree.leaf{+zw} Sp.Tree.nil{} Sp.Tree.con{+y1, +ys} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.leaf{zw}, Sp.Tree.con{y1, ys}), e0)
    case Sp.Tree.leaf{+zw} Sp.Tree.nil{} Sp.Tree.leaf{+yw} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.leaf{zw}, Sp.Tree.leaf{yw}), e0)
    case Sp.Tree.leaf{+zw} Sp.Tree.nil{} Sp.Tree.cell{+yt, +yd, +yk} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.leaf{zw}, Sp.Tree.cell{yt, yd, yk}), e0)
    case Sp.Tree.leaf{+zw} Sp.Tree.con{+x1, +xs} Sp.Tree.nil{} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.leaf{zw}, Sp.Tree.nil{}), e0)
    case Sp.Tree.leaf{+zw} Sp.Tree.con{+x1, +xs} Sp.Tree.con{+y1, +ys} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.leaf{zw}, Sp.Tree.con{y1, ys}), e0)
    case Sp.Tree.leaf{+zw} Sp.Tree.con{+x1, +xs} Sp.Tree.leaf{+yw} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.leaf{zw}, Sp.Tree.leaf{yw}), e0)
    case Sp.Tree.leaf{+zw} Sp.Tree.con{+x1, +xs} Sp.Tree.cell{+yt, +yd, +yk} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.leaf{zw}, Sp.Tree.cell{yt, yd, yk}), e0)
    case Sp.Tree.leaf{+zw} Sp.Tree.leaf{+xw} Sp.Tree.nil{} _ _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.leaf{zw}, Sp.Tree.nil{}), e0)
    case Sp.Tree.leaf{+zw} Sp.Tree.leaf{+xw} Sp.Tree.con{+y1, +ys} _ _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.leaf{zw}, Sp.Tree.con{y1, ys}), e0)
    case Sp.Tree.leaf{+zw} Sp.Tree.leaf{+xw} Sp.Tree.leaf{+yw} p0 e g0:
      leaf.sims(ds, es, zw, xw, yw, p0, e, g0)
    case Sp.Tree.leaf{+zw} Sp.Tree.leaf{+xw} Sp.Tree.cell{+yt, +yd, +yk} _ _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.leaf{zw}, Sp.Tree.cell{yt, yd, yk}), e0)
    case Sp.Tree.leaf{+zw} Sp.Tree.cell{+xt, +xd, +xk} Sp.Tree.nil{} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.leaf{zw}, Sp.Tree.nil{}), e0)
    case Sp.Tree.leaf{+zw} Sp.Tree.cell{+xt, +xd, +xk} Sp.Tree.con{+y1, +ys} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.leaf{zw}, Sp.Tree.con{y1, ys}), e0)
    case Sp.Tree.leaf{+zw} Sp.Tree.cell{+xt, +xd, +xk} Sp.Tree.leaf{+yw} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.leaf{zw}, Sp.Tree.leaf{yw}), e0)
    case Sp.Tree.leaf{+zw} Sp.Tree.cell{+xt, +xd, +xk} Sp.Tree.cell{+yt, +yd, +yk} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.leaf{zw}, Sp.Tree.cell{yt, yd, yk}), e0)
    case Sp.Tree.cell{+zt, +zd, +zk} Sp.Tree.nil{} Sp.Tree.nil{} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{zt, zd, zk}, Sp.Tree.nil{}), e0)
    case Sp.Tree.cell{+zt, +zd, +zk} Sp.Tree.nil{} Sp.Tree.con{+y1, +ys} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{zt, zd, zk}, Sp.Tree.con{y1, ys}), e0)
    case Sp.Tree.cell{+zt, +zd, +zk} Sp.Tree.nil{} Sp.Tree.leaf{+yw} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{zt, zd, zk}, Sp.Tree.leaf{yw}), e0)
    case Sp.Tree.cell{+zt, +zd, +zk} Sp.Tree.nil{} Sp.Tree.cell{+yt, +yd, +yk} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{zt, zd, zk}, Sp.Tree.cell{yt, yd, yk}), e0)
    case Sp.Tree.cell{+zt, +zd, +zk} Sp.Tree.con{+x1, +xs} Sp.Tree.nil{} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{zt, zd, zk}, Sp.Tree.nil{}), e0)
    case Sp.Tree.cell{+zt, +zd, +zk} Sp.Tree.con{+x1, +xs} Sp.Tree.con{+y1, +ys} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{zt, zd, zk}, Sp.Tree.con{y1, ys}), e0)
    case Sp.Tree.cell{+zt, +zd, +zk} Sp.Tree.con{+x1, +xs} Sp.Tree.leaf{+yw} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{zt, zd, zk}, Sp.Tree.leaf{yw}), e0)
    case Sp.Tree.cell{+zt, +zd, +zk} Sp.Tree.con{+x1, +xs} Sp.Tree.cell{+yt, +yd, +yk} _ e0 _:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{zt, zd, zk}, Sp.Tree.cell{yt, yd, yk}), e0)
    case Sp.Tree.cell{+zt, +zd, +zk} Sp.Tree.leaf{+xw} Sp.Tree.nil{} _ _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{zt, zd, zk}, Sp.Tree.nil{}), e0)
    case Sp.Tree.cell{+zt, +zd, +zk} Sp.Tree.leaf{+xw} Sp.Tree.con{+y1, +ys} _ _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{zt, zd, zk}, Sp.Tree.con{y1, ys}), e0)
    case Sp.Tree.cell{+zt, +zd, +zk} Sp.Tree.leaf{+xw} Sp.Tree.leaf{+yw} _ h0 g0:
      arr.sims(ds, es, f, rd, in, zt, zd, zk, xw, yw, arr.of(ds, zt, zd, zk, xw, h0), g0)
    case Sp.Tree.cell{+zt, +zd, +zk} Sp.Tree.leaf{+xw} Sp.Tree.cell{+yt, +yd, +yk} _ _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{zt, zd, zk}, Sp.Tree.cell{yt, yd, yk}), e0)
    case Sp.Tree.cell{+zt, +zd, +zk} Sp.Tree.cell{+xt, +xd, +xk} Sp.Tree.nil{} _ _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{zt, zd, zk}, Sp.Tree.nil{}), e0)
    case Sp.Tree.cell{+zt, +zd, +zk} Sp.Tree.cell{+xt, +xd, +xk} Sp.Tree.con{+y1, +ys} _ _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{zt, zd, zk}, Sp.Tree.con{y1, ys}), e0)
    case Sp.Tree.cell{+zt, +zd, +zk} Sp.Tree.cell{+xt, +xd, +xk} Sp.Tree.leaf{+yw} _ _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{zt, zd, zk}, Sp.Tree.leaf{yw}), e0)
    case Sp.Tree.cell{+zt, +zd, +zk} Sp.Tree.cell{+xt, +xd, +xk} Sp.Tree.cell{+yt, +yd, +yk} p0 Tuple{a, Tuple{b, c}} Tuple{i, Tuple{j, k}}:
      (Equal.trans(Nt.Cell, zt, xt, yt, a, i), (Equal.trans(Bool, zd, xd, yd, b, j), rep.sims(ds, es, f, rd, in, zk, xk, yk, p0, c, k)))
