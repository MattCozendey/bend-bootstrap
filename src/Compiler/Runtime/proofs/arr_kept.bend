# arrays: the flat arrays that a collection keeps, in trees
# ==========================================================

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./arr_spec.bend as A
import ./arr_els.bend as Ae
import ./arr_get.bend as Ag
import ./gc_kept.bend as Ke

# Parts of a tree
# ---------------

def kept.head.or(+b: Nat, +c: Nat, +es: List<&2, A.Blk>, +x: A.Blk, +y: Sp.Tree, +ys: Sp.Tree, h: Sp.Alt(Ke.Tree.off(Sp.Tree.con{y, ys}, b, c), A.Dir.has(es, b, x))) -> Sp.Alt(Ke.Tree.off(y, b, c), A.Dir.has(es, b, x)):
  match h:
    case Inl{o}:
      Inl{L.fst(Ke.Tree.off(y, b, c), Ke.Tree.off(ys, b, c), o)}
    case Inr{g}:
      Inr{g}

def kept.head(ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +y: Sp.Tree, +ys: Sp.Tree, h: Ke.Kept(ds, es, Sp.Tree.con{y, ys})) -> Ke.Kept(ds, es, y):
  match ds h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{a, more}:
      +b = A.Dir.end(rest)
      (kept.head.or(b, Nat.add(A.Blk.size(x), b), es, x, y, ys, a), kept.head(rest, es, y, ys, more))

def kept.tail.or(+b: Nat, +c: Nat, +es: List<&2, A.Blk>, +x: A.Blk, +y: Sp.Tree, +ys: Sp.Tree, h: Sp.Alt(Ke.Tree.off(Sp.Tree.con{y, ys}, b, c), A.Dir.has(es, b, x))) -> Sp.Alt(Ke.Tree.off(ys, b, c), A.Dir.has(es, b, x)):
  match h:
    case Inl{o}:
      Inl{L.snd(Ke.Tree.off(y, b, c), Ke.Tree.off(ys, b, c), o)}
    case Inr{g}:
      Inr{g}

def kept.tail(ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +y: Sp.Tree, +ys: Sp.Tree, h: Ke.Kept(ds, es, Sp.Tree.con{y, ys})) -> Ke.Kept(ds, es, ys):
  match ds h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{a, more}:
      +b = A.Dir.end(rest)
      (kept.tail.or(b, Nat.add(A.Blk.size(x), b), es, x, y, ys, a), kept.tail(rest, es, y, ys, more))

def kept.cell.or(+b: Nat, +c: Nat, +es: List<&2, A.Blk>, +x: A.Blk, +u: Nt.Cell, +e: Bool, +ys: Sp.Tree, h: Sp.Alt(Ke.Tree.off(Sp.Tree.cell{u, e, ys}, b, c), A.Dir.has(es, b, x))) -> Sp.Alt(Ke.Tree.off(ys, b, c), A.Dir.has(es, b, x)):
  match h:
    case Inl{o}:
      Inl{o}
    case Inr{g}:
      Inr{g}

def kept.cell(ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +u: Nt.Cell, +e: Bool, +ys: Sp.Tree, h: Ke.Kept(ds, es, Sp.Tree.cell{u, e, ys})) -> Ke.Kept(ds, es, ys):
  match ds h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{a, more}:
      +b = A.Dir.end(rest)
      (kept.cell.or(b, Nat.add(A.Blk.size(x), b), es, x, u, e, ys, a), kept.cell(rest, es, u, e, ys, more))

# Blocks
# ------

# the versions of a block are in it
def at.within(x: A.Blk, +b: Nat, +ws: List<&2, Nt.Wd>, +a: Nat, +ea: List<&2, A.Row()>, +end: Nat, h: Al.Block.is(x, b, ws, end), +at: {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}) -> Sp.And(Sp.Le(b, a), Sp.Le(1n+a, Nat.add(A.Blk.size(x), b))):
  match x h:
    case A.Blk{+u, +kb, +es, +us} Tuple{+i, Tuple{+low, _}}:
      +r = A.Sh.r(u)
      +n = Nt.Flat.size(kb)
      +p = A.Block.first(r, n, b)
      +hi = Nat.add(A.Block.size(r, n), b)
      +wd = Ag.blk.word(A.Blk{u, kb, es, us}, a, u, b, ea, ws, hi, (i, (low, K.le.refl(hi))), {==}, at)
      (K.le.trans(b, p, a, K.le.trans(b, 2n+b, p, L.le.up(2n, b), L.le.up(Nat.mul(n, 1n+r), 2n+b)), L.fst(Sp.Le(p, a), Sp.Le(a, A.Olds.top(r, us, p)), Ae.vers.le(r, us, es, p, a, ea, at))),
        K.le.trans(1n+a, 2n+Nat.add(r, a), hi, L.le.up(1n+r, a), L.snd(A.Is(ws, a, A.Sh.wd(u, b)), Sp.Le(2n+Nat.add(r, a), hi), wd)))
    case A.Gap{+n} _:
      K.none.some(List<&2, A.Row()>, Sp.And(Sp.Le(b, a), Sp.Le(1n+a, Nat.add(A.Blk.size(A.Gap{n}), b))), ea, at)

def never(a: Nat, h: Sp.Le(1n+a, a)) -> Empty:
  match a:
    case 0n:
      K.ff(Empty, h)
    case 1n+(+p):
      never(p, h)

# a block that a leaf has a word of is kept
def on.kept(+a: Nat, +s: Nat, +k: Nat, +b: Nat, +c: Nat, +es: List<&2, A.Blk>, +x: A.Blk, +lo: Sp.Le(b, a), +hi: Sp.Le(1n+a, c), h: Sp.Alt(Ke.Tree.off(Sp.Tree.leaf{Nt.Wd.arr{a, s, k}}, b, c), A.Dir.has(es, b, x))) -> A.Dir.has(es, b, x):
  match h:
    case Inl{Inl{lt}}:
      Empty.absurd(A.Dir.has(es, b, x), never(a, K.le.trans(1n+a, b, a, lt, lo)))
    case Inl{Inr{le}}:
      Empty.absurd(A.Dir.has(es, b, x), never(a, K.le.trans(1n+a, c, a, hi, le)))
    case Inr{g}:
      g

def has.kept(ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +a: Nat, +s: Nat, +k: Nat, +b: Nat, +x: A.Blk, +in: Sp.And(Sp.Le(b, a), Sp.Le(1n+a, Nat.add(A.Blk.size(x), b))), h: Ke.Kept(ds, es, Sp.Tree.leaf{Nt.Wd.arr{a, s, k}}), has: A.Dir.has(ds, b, x)) -> A.Dir.has(es, b, x):
  match ds h has:
    case Nil{} _ e:
      Empty.absurd(A.Dir.has(es, b, x), e)
    case Con{+y, +rest} Tuple{o, _} Inl{Tuple{+eb, ey}}:
      on.kept(a, s, k, b, Nat.add(A.Blk.size(x), b), es, x, L.fst(Sp.Le(b, a), Sp.Le(1n+a, Nat.add(A.Blk.size(x), b)), in), L.snd(Sp.Le(b, a), Sp.Le(1n+a, Nat.add(A.Blk.size(x), b)), in), (%eb : Sp.Alt(Ke.Tree.off(Sp.Tree.leaf{Nt.Wd.arr{a, s, k}}, _, Nat.add(A.Blk.size(x), _)), A.Dir.has(es, _, x)); %ey : Sp.Alt(Ke.Tree.off(Sp.Tree.leaf{Nt.Wd.arr{a, s, k}}, A.Dir.end(rest), Nat.add(A.Blk.size(_), A.Dir.end(rest))), A.Dir.has(es, A.Dir.end(rest), _)); o))
    case Con{+y, +rest} Tuple{_, more} Inr{g}:
      has.kept(rest, es, a, s, k, b, x, in, more, g)

def arr.kept(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +a: Nat, +s: Nat, +k: Nat, +z: Sp.Tree, +ws: List<&2, Nt.Wd>, +in: A.Dir.in(ds, ws), +kp: Ke.Kept(ds, es, Sp.Tree.leaf{Nt.Wd.arr{a, s, k}}), h: A.Arr(ds, a, s, k, z)) -> A.Arr(es, a, s, k, z):
  (+t, (+ea, ((+b, (+x, (+has, (sh, at0)))), rest))) = h
  +at = {at0 : {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}}
  (t, (ea, ((b, (x, (has.kept(ds, es, a, s, k, b, x, at.within(x, b, ws, a, ea, A.Dir.end(ds), Al.dir.block(ds, ws, b, x, in, has), at), kp, has), (sh, at)))), rest)))

# Trees
# -----

def rep.kept(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, x: Sp.Tree, y: Sp.Tree, +ws: List<&2, Nt.Wd>, +in: A.Dir.in(ds, ws), k: Ke.Kept(ds, es, y), h: A.Rep(ds, x, y)) -> A.Rep(es, x, y):
  match x y k h:
    case Sp.Tree.nil{} Sp.Tree.nil{} _ _:
      Unit{}
    case Sp.Tree.nil{} Sp.Tree.con{+y1, +ys} _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.nil{}, Sp.Tree.con{y1, ys}), e0)
    case Sp.Tree.nil{} Sp.Tree.leaf{+w} _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.nil{}, Sp.Tree.leaf{w}), e0)
    case Sp.Tree.nil{} Sp.Tree.cell{+u, +e, +ys} _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.nil{}, Sp.Tree.cell{u, e, ys}), e0)
    case Sp.Tree.con{+x1, +xs} Sp.Tree.nil{} _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.con{x1, xs}, Sp.Tree.nil{}), e0)
    case Sp.Tree.con{+x1, +xs} Sp.Tree.con{+y1, +ys} +k0 Tuple{a, b}:
      (rep.kept(ds, es, x1, y1, ws, in, kept.head(ds, es, y1, ys, k0), a), rep.kept(ds, es, xs, ys, ws, in, kept.tail(ds, es, y1, ys, k0), b))
    case Sp.Tree.con{+x1, +xs} Sp.Tree.leaf{+w} _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.con{x1, xs}, Sp.Tree.leaf{w}), e0)
    case Sp.Tree.con{+x1, +xs} Sp.Tree.cell{+u, +e, +ys} _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.con{x1, xs}, Sp.Tree.cell{u, e, ys}), e0)
    case Sp.Tree.leaf{+v} Sp.Tree.nil{} _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.leaf{v}, Sp.Tree.nil{}), e0)
    case Sp.Tree.leaf{+v} Sp.Tree.con{+y1, +ys} _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.leaf{v}, Sp.Tree.con{y1, ys}), e0)
    case Sp.Tree.leaf{+v} Sp.Tree.leaf{+w} _ h0:
      h0
    case Sp.Tree.leaf{+v} Sp.Tree.cell{+u, +e, +ys} _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.leaf{v}, Sp.Tree.cell{u, e, ys}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.nil{} _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.nil{}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.con{+y1, +ys} _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.con{y1, ys}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.arr{+a, +s, +k}} +k0 h0:
      arr.kept(ds, es, a, s, k, Sp.Tree.cell{t, d, xs}, ws, in, k0, h0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.ptr{+w0, +w1, +w2}} _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.ptr{w0, w1, w2}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.ctor{+w0}} _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.ctor{w0}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.odd{+w0}} _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.odd{w0}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.lab{+w0}} _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.lab{w0}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.rfl{}} _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.rfl{}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.opq{}} _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.opq{}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.nil{}} _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.nil{}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.nat{+w0}} _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.nat{w0}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.word{+w0, +w1}} _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.word{w0, w1}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.u32{+w0}} _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.u32{w0}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.fun{+w0}} _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.fun{w0}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.exp{+w0}} _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.exp{w0}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.none{}} _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.none{}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.hdr{+w0, +w1}} _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.hdr{w0, w1}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.fwd{+w0}} _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.fwd{w0}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.adr{+w0}} _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.adr{w0}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.num{+w0}} _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.num{w0}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.flat{+w0, +w1}} _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.flat{w0, w1}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.slot{+w0, +w1}} _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.slot{w0, w1}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.raw{+w0}} _ e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.raw{w0}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.cell{+u, +e, +ys} +k0 Tuple{a, Tuple{b, c}}:
      (a, (b, rep.kept(ds, es, xs, ys, ws, in, kept.cell(ds, es, u, e, ys, k0), c)))
