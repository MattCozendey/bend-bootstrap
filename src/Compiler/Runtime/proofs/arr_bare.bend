# arrays: blocks with their first versions only
# =============================================
#
# A sweep leaves each block with the newest elements as its first version, and no entry of the log.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./gc_lin.bend as L
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./arr_spec.bend as A
import ./arr_mem.bend as Am
import ./arr_ops.bend as Ao
import ./arr_take.bend as Ak
import ./arr_gap.bend as Agp

def Bare(x: A.Blk) -> A.Blk:
  match x:
    case A.Blk{t, k, es, _}:
      A.Blk{t, k, es, Nil{}}
    case A.Gap{n}:
      A.Gap{n}
    case A.Log{n, vs}:
      A.Log{n, vs}

def Bares(ds: List<&2, A.Blk>) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{+x, rest}:
      Sp.And({Bare(x) == x : A.Blk}, Bares(rest))

# the first word of the block x at b, and what the sweep puts there
def Head(x: A.Blk, +b: Nat) -> Nat:
  match x:
    case A.Blk{_, _, _, us}:
      A.Olds.top(us, 2n+b)
    case A.Gap{_}:
      0n
    case A.Log{_, _}:
      1n

def bare.bare(x: A.Blk) -> {Bare(Bare(x)) == Bare(x) : A.Blk}:
  match x:
    case A.Blk{_, _, _, _}:
      {==}
    case A.Gap{_}:
      {==}
    case A.Log{_, _}:
      {==}

def bare.size(x: A.Blk) -> {A.Blk.size(Bare(x)) == A.Blk.size(x) : Nat}:
  match x:
    case A.Blk{_, _, _, _}:
      {==}
    case A.Gap{_}:
      {==}
    case A.Log{_, _}:
      {==}

def head.is(x: A.Blk, +b: Nat, -ws: List<&2, Nt.Wd>, h: A.Blk.in(x, ws, b)) -> A.Is(ws, b, Nt.Wd.num{Head(x, b)}):
  match x h:
    case A.Blk{_, _, _, _} Tuple{i, _}:
      i
    case A.Gap{_} Tuple{i, _}:
      i
    case A.Log{_, _} Tuple{i, _}:
      i

def len.of(-t: A.Sh, -k: Nat, -es: List<&2, A.Row()>, h: Sp.And(A.Sh.fine(t), Sp.And(Sp.Le(k, Nt.Flat.depth()), {A.Els.len(es) == Nt.Flat.size(k) : Nat}))) -> {A.Els.len(es) == Nt.Flat.size(k) : Nat}:
  (_, (_, e)) = h
  e

# the block x at b after the sweep put its first word there
def bare.in(x: A.Blk, +b: Nat, +ws: List<&2, Nt.Wd>, fine: A.Blk.fine(x, b), in: A.Blk.in(x, ws, b)) -> Sp.And(A.Blk.fine(Bare(x), b), A.Blk.in(Bare(x), Nt.Flat.sets(ws, b, Nt.Wd.num{Head(Bare(x), b)}), b)):
  match x fine in:
    case A.Blk{+t, +k, +es, +us} Tuple{+fi, Tuple{+fe, _}} Tuple{_, Tuple{j, Tuple{s, l}}}:
      +w = {Nt.Wd.num{2n+b} : Nt.Wd}
      +ps = {[Am.Put{b, w}] : List<&2, Am.Put>}
      +n = Nt.Flat.size(k)
      +r = A.Sh.r(t)
      +hi = {Nat.add(A.Block.size(r, n), b) : Nat}
      +o = {(Inl{K.le.refl(1n+b)}, Unit{}) : Am.Out(ps, 1n+b, hi)}
      ((fi, (fe, Unit{})), (Am.sets.same(ws, b, w), (Am.is.out(ps, ws, 1n+b, hi, 1n+b, Nt.Wd.num{n}, K.le.refl(1n+b), L.lin([Nat.mul(n, r), b], L.P{L.C{2n}, L.V{1n}}, L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, [], Unit{}, {==}), o, j),
        (Am.is.out(ps, ws, 1n+b, hi, 2n+b, A.Sh.wd(t, b), L.lin([b], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{2n}, L.V{0n}}, [], Unit{}, {==}), L.lin([Nat.mul(n, r), b], L.P{L.C{3n}, L.V{1n}}, L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, [], Unit{}, {==}), o, s),
          Am.els.out(r, es, ps, ws, 1n+b, hi, 3n+b, L.lin([b], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{3n}, L.V{0n}}, [], Unit{}, {==}), Am.els.end(r, A.Els.len(es), n, b, len.of(t, k, es, fi)), o, fe, l)))))
    case A.Gap{+n} _ Tuple{_, j}:
      +w = {Nt.Wd.num{0n} : Nt.Wd}
      (Unit{}, (Am.sets.same(ws, b, w), Am.is.out([Am.Put{b, w}], ws, 1n+b, 2n+b, 1n+b, Nt.Wd.num{2n+n}, K.le.refl(1n+b), K.le.refl(2n+b), (Inl{K.le.refl(1n+b)}, Unit{}), j)))
    case A.Log{+n, +vs} +fine0 Tuple{_, Tuple{j, Tuple{s, l}}}:
      +w = {Nt.Wd.num{1n} : Nt.Wd}
      +ps = {[Am.Put{b, w}] : List<&2, Am.Put>}
      +hi = A.Ents.end(vs, b)
      +lo = Am.ents.low(vs, b)
      +o = {(Inl{K.le.refl(1n+b)}, Unit{}) : Am.Out(ps, 1n+b, hi)}
      (fine0, (Am.sets.same(ws, b, w), (Am.is.out(ps, ws, 1n+b, hi, 1n+b, Nt.Wd.num{3n+n}, K.le.refl(1n+b), L.lin([b, hi], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (lo, Unit{}), {==}), o, j),
        (Am.is.out(ps, ws, 1n+b, hi, 2n+b, Nt.Wd.num{hi}, L.lin([b], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{2n}, L.V{0n}}, [], Unit{}, {==}), lo, o, s), Am.ents.out(vs, ps, ws, 1n+b, hi, b, L.lin([b], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{3n}, L.V{0n}}, [], Unit{}, {==}), K.le.refl(hi), o, l)))))

def Exp.first(+p: Nat, +b: Nat) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.if.run(Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{p}, Nt.Wd.num{2n}), Some{Nt.Wd.num{p}}, Nt.Exp.op.run(Nt.Op.span{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{b}, Nt.Wd.num{2n}), Some{Nt.Wd.adr{0n}}))

def first.exp(x: A.Blk, +b: Nat, +fb: {Nt.Nat.fits(2n+b) == True{} : Bool}, top: Agp.Tops(x, b)) -> {Exp.first(Head(x, b), b) == Some{Nt.Wd.num{Head(Bare(x), b)}} : Maybe<&2, Nt.Wd>}:
  match x top:
    case A.Gap{_} _:
      {==}
    case A.Log{_, _} _:
      {==}
    case A.Blk{_, _, _, +us} le:
      +p = A.Olds.top(us, 2n+b)
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{p}, Nt.Wd.num{2n}), Some{False{}}, O.less.no(p, 2n, le)) :
        {Nt.Exp.if.run(_, Some{Nt.Wd.num{p}}, Nt.Exp.op.run(Nt.Op.span{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{b}, Nt.Wd.num{2n}), Some{Nt.Wd.adr{0n}})) == Some{Nt.Wd.num{2n+b}} : Maybe<&2, Nt.Wd>}
      Ao.op.at(Nt.Op.span{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{b}, Nt.Wd.num{2n}), Some{Nt.Wd.adr{0n}}, Nt.Wd.adr{2n+b}, Nt.Wd.adr{0n}, Some{Nt.Wd.num{2n+b}}, Ao.plus(b, 2n, 2n+b, {==}, fb), {==}, Ao.num.adr(2n+b, fb))

# Directories
# -----------

def olds.of(x: A.Blk) -> List<&2, A.Old>:
  match x:
    case A.Blk{_, _, _, us}:
      us
    case _:
      Nil{}

def blk.linked(x: A.Blk, +b: Nat, +ds: List<&2, A.Blk>, e: {Bare(x) == x : A.Blk}) -> A.Blk.linked(x, b, ds):
  match x:
    case A.Blk{+t, +k, +es, +us}:
      %Equal.cong(A.Blk, List<&2, A.Old>, y => olds.of(y), A.Blk{t, k, es, Nil{}}, A.Blk{t, k, es, us}, e) : A.Olds.linked(t, _, b, ds)
      Unit{}
    case A.Gap{_}:
      Unit{}
    case A.Log{_, _}:
      Unit{}

def bares.linked(xs: List<&2, A.Blk>, +ds: List<&2, A.Blk>, h: Bares(xs)) -> A.Dir.linked(xs, ds):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{e, more}:
      (blk.linked(x, A.Dir.end(rest), ds, e), bares.linked(rest, ds, more))

def blk.vers(x: A.Blk, e: {Bare(x) == x : A.Blk}) -> {A.Blk.vers(x) == 0n : Nat}:
  match x:
    case A.Blk{+t, +k, +es, +us}:
      %Equal.cong(A.Blk, List<&2, A.Old>, y => olds.of(y), A.Blk{t, k, es, Nil{}}, A.Blk{t, k, es, us}, e) : {A.Olds.len(_) == 0n : Nat}
      {==}
    case A.Gap{_}:
      {==}
    case A.Log{_, _}:
      {==}

def bares.vers(xs: List<&2, A.Blk>, h: Bares(xs)) -> {A.Dir.vers(xs) == 0n : Nat}:
  match xs h:
    case Nil{} _:
      {==}
    case Con{+x, +rest} Tuple{e, more}:
      %Equal.sym(Nat, A.Blk.vers(x), 0n, blk.vers(x, e)) : {Nat.add(_, A.Dir.vers(rest)) == 0n : Nat}
      bares.vers(rest, more)

# the log of such a directory is right when no chunk is in use
def bares.log(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, i: A.Is(ws, 5n, Nt.Wd.num{0n}), +h: Bares(ds)) -> A.Log.is(ds, ws):
  (Inl{i}, (bares.linked(ds, ds, h), (%Equal.sym(Nat, A.Dir.vers(ds), 0n, bares.vers(ds, h)) : Sp.Le(_, A.Dir.ents(ds)); K.le.of_zero(A.Dir.ents(ds)))))
