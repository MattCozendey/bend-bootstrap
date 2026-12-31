import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./scan_steps.bend as S
import ./bulk_mark.bend as Bm

# The test of a mark is what the laws of the steps ask for
# ========================================================

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mb() -> Data:
  Maybe<&2, Bool>

def or.l(a: Bool, -b: Bool, h: Yes(a)) -> Yes(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff(Yes(b), h)

def or.r(a: Bool, -b: Bool, h: Yes(b)) -> Yes(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def or.e(a: Bool, -b: Bool, h: Yes(Bool.or(a, b))) -> Sp.Alt(Yes(a), Yes(b)):
  match a:
    case True{}:
      Inl{{==}}
    case False{}:
      Inr{h}

def no.of(m: Mb(), h: {m == Some{False{}} : Mb()}) -> Yes(Bm.Is.no(m)):
  %Equal.sym(Mb(), m, Some{False{}}, h) : Yes(Bm.Is.no(_))
  {==}

def no.to(m: Mb(), h: Yes(Bm.Is.no(m))) -> {m == Some{False{}} : Mb()}:
  match m:
    case Some{False{}}:
      {==}
    case Some{True{}}:
      K.ff({Some{True{}} == Some{False{}} : Mb()}, h)
    case None{}:
      K.ff({None{} == Some{False{}} : Mb()}, h)

# The words of a scan
# -------------------

def past.of(+b: Nat, +lo: Nat, +hi: Nat, h: S.Past(b, lo, hi)) -> Yes(Bm.Past.ok(b, lo, hi)):
  match h:
    case Tuple{+f, Inl{+l}}:
      K.and.i(Nt.Nat.fits(b), Bool.or(Nat.is_lt(b, lo), Nat.is_le(hi, b)), f, or.l(Nat.is_lt(b, lo), Nat.is_le(hi, b), K.le.lt(b, lo, l)))
    case Tuple{+f, Inr{+r}}:
      K.and.i(Nt.Nat.fits(b), Bool.or(Nat.is_lt(b, lo), Nat.is_le(hi, b)), f, or.r(Nat.is_lt(b, lo), Nat.is_le(hi, b), r))

def past.side(+b: Nat, +lo: Nat, +hi: Nat, h: Sp.Alt(Yes(Nat.is_lt(b, lo)), Yes(Nat.is_le(hi, b)))) -> Sp.Alt(Sp.Le(1n+b, lo), Sp.Le(hi, b)):
  match h:
    case Inl{l}:
      Inl{K.lt.le(b, lo, l)}
    case Inr{r}:
      Inr{r}

def past.to(+b: Nat, +lo: Nat, +hi: Nat, +h: Yes(Bm.Past.ok(b, lo, hi))) -> S.Past(b, lo, hi):
  (K.and.l(Nt.Nat.fits(b), Bool.or(Nat.is_lt(b, lo), Nat.is_le(hi, b)), h), past.side(b, lo, hi, or.e(Nat.is_lt(b, lo), Nat.is_le(hi, b), K.and.r(Nt.Nat.fits(b), Bool.or(Nat.is_lt(b, lo), Nat.is_le(hi, b)), h))))

def Sized(+n: Maybe<&2, Nt.Wd>, +b: Nat, +top: Nat, +hi: Nat, +end: Nat) -> Data:
  Hp.Ex(Nat, k => Sp.And({n == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}, Sp.And(Sp.Le(1n, k), Sp.And(Sp.Le(Nat.add(k, b), hi), Sp.And(Sp.Le(Nat.add(k, b), top), Sp.Le(Nat.add(k, top), end))))))

def size.of(+n: Maybe<&2, Nt.Wd>, +b: Nat, +top: Nat, +hi: Nat, +end: Nat, h: Sized(n, b, top, hi, end)) -> Yes(Bm.Size.ok(n, b, top, hi, end)):
  (+k, (+e, (+a, (+c, (+d, +f))))) = h
  %Equal.sym(Maybe<&2, Nt.Wd>, n, Some{Nt.Wd.num{k}}, e) : Yes(Bm.Size.ok(_, b, top, hi, end))
  K.and.i(Nat.is_le(1n, k), Nat.is_le(Nat.add(k, b), hi) && (Nat.is_le(Nat.add(k, b), top) && Nat.is_le(Nat.add(k, top), end)), a,
    K.and.i(Nat.is_le(Nat.add(k, b), hi), Nat.is_le(Nat.add(k, b), top) && Nat.is_le(Nat.add(k, top), end), c, K.and.i(Nat.is_le(Nat.add(k, b), top), Nat.is_le(Nat.add(k, top), end), d, f)))

def size.num(+k: Nat, +b: Nat, +top: Nat, +hi: Nat, +end: Nat, +h: Yes(Bm.Size.ok(Some{Nt.Wd.num{k}}, b, top, hi, end))) -> Sized(Some{Nt.Wd.num{k}}, b, top, hi, end):
  +r = K.and.r(Nat.is_le(1n, k), Nat.is_le(Nat.add(k, b), hi) && (Nat.is_le(Nat.add(k, b), top) && Nat.is_le(Nat.add(k, top), end)), h)
  +q = K.and.r(Nat.is_le(Nat.add(k, b), hi), Nat.is_le(Nat.add(k, b), top) && Nat.is_le(Nat.add(k, top), end), r)
  (k, ({==}, (K.and.l(Nat.is_le(1n, k), Nat.is_le(Nat.add(k, b), hi) && (Nat.is_le(Nat.add(k, b), top) && Nat.is_le(Nat.add(k, top), end)), h),
    (K.and.l(Nat.is_le(Nat.add(k, b), hi), Nat.is_le(Nat.add(k, b), top) && Nat.is_le(Nat.add(k, top), end), r), (K.and.l(Nat.is_le(Nat.add(k, b), top), Nat.is_le(Nat.add(k, top), end), q), K.and.r(Nat.is_le(Nat.add(k, b), top), Nat.is_le(Nat.add(k, top), end), q))))))

def size.to(n: Maybe<&2, Nt.Wd>, +b: Nat, +top: Nat, +hi: Nat, +end: Nat, h: Yes(Bm.Size.ok(n, b, top, hi, end))) -> Sized(n, b, top, hi, end):
  match n:
    case Some{Nt.Wd.num{+k}}:
      size.num(k, b, top, hi, end, h)
    case Some{Nt.Wd.ptr{+w0, +w1, +w2, +w3}}:
      K.ff(Sized(Some{Nt.Wd.ptr{w0, w1, w2, w3}}, b, top, hi, end), h)
    case Some{Nt.Wd.ctor{+w0}}:
      K.ff(Sized(Some{Nt.Wd.ctor{w0}}, b, top, hi, end), h)
    case Some{Nt.Wd.odd{+w0}}:
      K.ff(Sized(Some{Nt.Wd.odd{w0}}, b, top, hi, end), h)
    case Some{Nt.Wd.lab{+w0}}:
      K.ff(Sized(Some{Nt.Wd.lab{w0}}, b, top, hi, end), h)
    case Some{Nt.Wd.rfl{}}:
      K.ff(Sized(Some{Nt.Wd.rfl{}}, b, top, hi, end), h)
    case Some{Nt.Wd.opq{}}:
      K.ff(Sized(Some{Nt.Wd.opq{}}, b, top, hi, end), h)
    case Some{Nt.Wd.nil{}}:
      K.ff(Sized(Some{Nt.Wd.nil{}}, b, top, hi, end), h)
    case Some{Nt.Wd.nat{+w0}}:
      K.ff(Sized(Some{Nt.Wd.nat{w0}}, b, top, hi, end), h)
    case Some{Nt.Wd.word{+w0, +w1}}:
      K.ff(Sized(Some{Nt.Wd.word{w0, w1}}, b, top, hi, end), h)
    case Some{Nt.Wd.u32{+w0}}:
      K.ff(Sized(Some{Nt.Wd.u32{w0}}, b, top, hi, end), h)
    case Some{Nt.Wd.fun{+w0}}:
      K.ff(Sized(Some{Nt.Wd.fun{w0}}, b, top, hi, end), h)
    case Some{Nt.Wd.exp{+w0}}:
      K.ff(Sized(Some{Nt.Wd.exp{w0}}, b, top, hi, end), h)
    case Some{Nt.Wd.none{}}:
      K.ff(Sized(Some{Nt.Wd.none{}}, b, top, hi, end), h)
    case Some{Nt.Wd.hdr{+w0, +w1}}:
      K.ff(Sized(Some{Nt.Wd.hdr{w0, w1}}, b, top, hi, end), h)
    case Some{Nt.Wd.fwd{+w0}}:
      K.ff(Sized(Some{Nt.Wd.fwd{w0}}, b, top, hi, end), h)
    case Some{Nt.Wd.adr{+w0}}:
      K.ff(Sized(Some{Nt.Wd.adr{w0}}, b, top, hi, end), h)
    case Some{Nt.Wd.arr{+w0, +w1, +w2, +w3}}:
      K.ff(Sized(Some{Nt.Wd.arr{w0, w1, w2, w3}}, b, top, hi, end), h)
    case Some{Nt.Wd.flat{+w0, +w1}}:
      K.ff(Sized(Some{Nt.Wd.flat{w0, w1}}, b, top, hi, end), h)
    case Some{Nt.Wd.slot{+w0, +w1}}:
      K.ff(Sized(Some{Nt.Wd.slot{w0, w1}}, b, top, hi, end), h)
    case Some{Nt.Wd.raw{+w0}}:
      K.ff(Sized(Some{Nt.Wd.raw{w0}}, b, top, hi, end), h)
    case None{}:
      K.ff(Sized(None{}, b, top, hi, end), h)

# the first word of the cell, as in S.Cell
def First(+f: Nt.Wd, +t: Nt.Cell, +b: Nat, +top: Nat, +hi: Nat, +end: Nat) -> Data:
  Sp.Alt(Hp.Ex(Nat, c => Sp.And({f == Nt.Wd.fwd{c} : Nt.Wd}, Sp.Le(1n+c, end))),
    Hp.Ex(Nat, k => Sp.And(Sp.And({Nt.Test.run(Nt.Test.fwd{}, f, Nt.Wd.none{}) == Some{False{}} : Mb()}, {Nt.Op.size.of(t, f) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}),
      Sp.And(Sp.Le(1n, k), Sp.And(Sp.Le(Nat.add(k, b), hi), Sp.And(Sp.Le(Nat.add(k, b), top), Sp.Le(Nat.add(k, top), end)))))))

def first.whole(f: Nt.Wd, +t: Nt.Cell, +b: Nat, +top: Nat, +hi: Nat, +end: Nat, +e: {Nt.Test.run(Nt.Test.fwd{}, f, Nt.Wd.none{}) == Some{False{}} : Mb()}, +z: Yes(Bm.Size.ok(Nt.Op.size.of(t, f), b, top, hi, end))) -> Yes(Bm.First.ok(f, t, b, top, hi, end)):
  match f:
    case Nt.Wd.fwd{+c}:
      K.ft(Yes(Nat.is_lt(c, end)), K.some.inj(Bool, True{}, False{}, e))
    case Nt.Wd.ptr{+w0, +w1, +w2, +w3}:
      K.and.i(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.ptr{w0, w1, w2, w3}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.ptr{w0, w1, w2, w3}), b, top, hi, end), no.of(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.ptr{w0, w1, w2, w3}, Nt.Wd.none{}), e), z)
    case Nt.Wd.ctor{+w0}:
      K.and.i(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.ctor{w0}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.ctor{w0}), b, top, hi, end), no.of(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.ctor{w0}, Nt.Wd.none{}), e), z)
    case Nt.Wd.odd{+w0}:
      K.and.i(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.odd{w0}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.odd{w0}), b, top, hi, end), no.of(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.odd{w0}, Nt.Wd.none{}), e), z)
    case Nt.Wd.lab{+w0}:
      K.and.i(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.lab{w0}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.lab{w0}), b, top, hi, end), no.of(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.lab{w0}, Nt.Wd.none{}), e), z)
    case Nt.Wd.rfl{}:
      K.and.i(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.rfl{}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.rfl{}), b, top, hi, end), no.of(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.rfl{}, Nt.Wd.none{}), e), z)
    case Nt.Wd.opq{}:
      K.and.i(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.opq{}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.opq{}), b, top, hi, end), no.of(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.opq{}, Nt.Wd.none{}), e), z)
    case Nt.Wd.nil{}:
      K.and.i(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.nil{}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.nil{}), b, top, hi, end), no.of(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.nil{}, Nt.Wd.none{}), e), z)
    case Nt.Wd.nat{+w0}:
      K.and.i(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.nat{w0}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.nat{w0}), b, top, hi, end), no.of(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.nat{w0}, Nt.Wd.none{}), e), z)
    case Nt.Wd.word{+w0, +w1}:
      K.and.i(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.word{w0, w1}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.word{w0, w1}), b, top, hi, end), no.of(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.word{w0, w1}, Nt.Wd.none{}), e), z)
    case Nt.Wd.u32{+w0}:
      K.and.i(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.u32{w0}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.u32{w0}), b, top, hi, end), no.of(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.u32{w0}, Nt.Wd.none{}), e), z)
    case Nt.Wd.fun{+w0}:
      K.and.i(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.fun{w0}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.fun{w0}), b, top, hi, end), no.of(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.fun{w0}, Nt.Wd.none{}), e), z)
    case Nt.Wd.exp{+w0}:
      K.and.i(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.exp{w0}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.exp{w0}), b, top, hi, end), no.of(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.exp{w0}, Nt.Wd.none{}), e), z)
    case Nt.Wd.none{}:
      K.and.i(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.none{}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.none{}), b, top, hi, end), no.of(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.none{}, Nt.Wd.none{}), e), z)
    case Nt.Wd.hdr{+w0, +w1}:
      K.and.i(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.hdr{w0, w1}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.hdr{w0, w1}), b, top, hi, end), no.of(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.hdr{w0, w1}, Nt.Wd.none{}), e), z)
    case Nt.Wd.adr{+w0}:
      K.and.i(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.adr{w0}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.adr{w0}), b, top, hi, end), no.of(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.adr{w0}, Nt.Wd.none{}), e), z)
    case Nt.Wd.num{+w0}:
      K.and.i(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.num{w0}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.num{w0}), b, top, hi, end), no.of(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.num{w0}, Nt.Wd.none{}), e), z)
    case Nt.Wd.arr{+w0, +w1, +w2, +w3}:
      K.and.i(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.arr{w0, w1, w2, w3}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.arr{w0, w1, w2, w3}), b, top, hi, end), no.of(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.arr{w0, w1, w2, w3}, Nt.Wd.none{}), e), z)
    case Nt.Wd.flat{+w0, +w1}:
      K.and.i(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.flat{w0, w1}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.flat{w0, w1}), b, top, hi, end), no.of(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.flat{w0, w1}, Nt.Wd.none{}), e), z)
    case Nt.Wd.slot{+w0, +w1}:
      K.and.i(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.slot{w0, w1}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.slot{w0, w1}), b, top, hi, end), no.of(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.slot{w0, w1}, Nt.Wd.none{}), e), z)
    case Nt.Wd.raw{+w0}:
      K.and.i(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.raw{w0}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.raw{w0}), b, top, hi, end), no.of(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.raw{w0}, Nt.Wd.none{}), e), z)
def first.of(+f: Nt.Wd, +t: Nt.Cell, +b: Nat, +top: Nat, +hi: Nat, +end: Nat, h: First(f, t, b, top, hi, end)) -> Yes(Bm.First.ok(f, t, b, top, hi, end)):
  match h:
    case Inl{Tuple{+c, Tuple{+e, +l}}}:
      %Equal.sym(Nt.Wd, f, Nt.Wd.fwd{c}, e) : Yes(Bm.First.ok(_, t, b, top, hi, end))
      K.le.lt(c, end, l)
    case Inr{Tuple{+k, Tuple{Tuple{+e, +z}, +r}}}:
      first.whole(f, t, b, top, hi, end, e, size.of(Nt.Op.size.of(t, f), b, top, hi, end, (k, (z, r))))

def first.big(+f: Nt.Wd, +t: Nt.Cell, +b: Nat, +top: Nat, +hi: Nat, +end: Nat, +e: {Nt.Test.run(Nt.Test.fwd{}, f, Nt.Wd.none{}) == Some{False{}} : Mb()}, h: Sized(Nt.Op.size.of(t, f), b, top, hi, end)) -> First(f, t, b, top, hi, end):
  (+k, (+z, +r)) = h
  Inr{(k, ((e, z), r))}

def first.to(f: Nt.Wd, +t: Nt.Cell, +b: Nat, +top: Nat, +hi: Nat, +end: Nat, +h: Yes(Bm.First.ok(f, t, b, top, hi, end))) -> First(f, t, b, top, hi, end):
  match f:
    case Nt.Wd.fwd{+c}:
      Inl{(c, ({==}, K.lt.le(c, end, h)))}
    case Nt.Wd.ptr{+w0, +w1, +w2, +w3}:
      first.big(Nt.Wd.ptr{w0, w1, w2, w3}, t, b, top, hi, end, no.to(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.ptr{w0, w1, w2, w3}, Nt.Wd.none{}), K.and.l(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.ptr{w0, w1, w2, w3}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.ptr{w0, w1, w2, w3}), b, top, hi, end), h)),
        size.to(Nt.Op.size.of(t, Nt.Wd.ptr{w0, w1, w2, w3}), b, top, hi, end, K.and.r(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.ptr{w0, w1, w2, w3}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.ptr{w0, w1, w2, w3}), b, top, hi, end), h)))
    case Nt.Wd.ctor{+w0}:
      first.big(Nt.Wd.ctor{w0}, t, b, top, hi, end, no.to(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.ctor{w0}, Nt.Wd.none{}), K.and.l(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.ctor{w0}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.ctor{w0}), b, top, hi, end), h)),
        size.to(Nt.Op.size.of(t, Nt.Wd.ctor{w0}), b, top, hi, end, K.and.r(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.ctor{w0}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.ctor{w0}), b, top, hi, end), h)))
    case Nt.Wd.odd{+w0}:
      first.big(Nt.Wd.odd{w0}, t, b, top, hi, end, no.to(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.odd{w0}, Nt.Wd.none{}), K.and.l(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.odd{w0}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.odd{w0}), b, top, hi, end), h)),
        size.to(Nt.Op.size.of(t, Nt.Wd.odd{w0}), b, top, hi, end, K.and.r(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.odd{w0}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.odd{w0}), b, top, hi, end), h)))
    case Nt.Wd.lab{+w0}:
      first.big(Nt.Wd.lab{w0}, t, b, top, hi, end, no.to(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.lab{w0}, Nt.Wd.none{}), K.and.l(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.lab{w0}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.lab{w0}), b, top, hi, end), h)),
        size.to(Nt.Op.size.of(t, Nt.Wd.lab{w0}), b, top, hi, end, K.and.r(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.lab{w0}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.lab{w0}), b, top, hi, end), h)))
    case Nt.Wd.rfl{}:
      first.big(Nt.Wd.rfl{}, t, b, top, hi, end, no.to(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.rfl{}, Nt.Wd.none{}), K.and.l(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.rfl{}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.rfl{}), b, top, hi, end), h)),
        size.to(Nt.Op.size.of(t, Nt.Wd.rfl{}), b, top, hi, end, K.and.r(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.rfl{}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.rfl{}), b, top, hi, end), h)))
    case Nt.Wd.opq{}:
      first.big(Nt.Wd.opq{}, t, b, top, hi, end, no.to(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.opq{}, Nt.Wd.none{}), K.and.l(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.opq{}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.opq{}), b, top, hi, end), h)),
        size.to(Nt.Op.size.of(t, Nt.Wd.opq{}), b, top, hi, end, K.and.r(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.opq{}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.opq{}), b, top, hi, end), h)))
    case Nt.Wd.nil{}:
      first.big(Nt.Wd.nil{}, t, b, top, hi, end, no.to(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.nil{}, Nt.Wd.none{}), K.and.l(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.nil{}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.nil{}), b, top, hi, end), h)),
        size.to(Nt.Op.size.of(t, Nt.Wd.nil{}), b, top, hi, end, K.and.r(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.nil{}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.nil{}), b, top, hi, end), h)))
    case Nt.Wd.nat{+w0}:
      first.big(Nt.Wd.nat{w0}, t, b, top, hi, end, no.to(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.nat{w0}, Nt.Wd.none{}), K.and.l(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.nat{w0}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.nat{w0}), b, top, hi, end), h)),
        size.to(Nt.Op.size.of(t, Nt.Wd.nat{w0}), b, top, hi, end, K.and.r(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.nat{w0}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.nat{w0}), b, top, hi, end), h)))
    case Nt.Wd.word{+w0, +w1}:
      first.big(Nt.Wd.word{w0, w1}, t, b, top, hi, end, no.to(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.word{w0, w1}, Nt.Wd.none{}), K.and.l(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.word{w0, w1}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.word{w0, w1}), b, top, hi, end), h)),
        size.to(Nt.Op.size.of(t, Nt.Wd.word{w0, w1}), b, top, hi, end, K.and.r(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.word{w0, w1}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.word{w0, w1}), b, top, hi, end), h)))
    case Nt.Wd.u32{+w0}:
      first.big(Nt.Wd.u32{w0}, t, b, top, hi, end, no.to(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.u32{w0}, Nt.Wd.none{}), K.and.l(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.u32{w0}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.u32{w0}), b, top, hi, end), h)),
        size.to(Nt.Op.size.of(t, Nt.Wd.u32{w0}), b, top, hi, end, K.and.r(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.u32{w0}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.u32{w0}), b, top, hi, end), h)))
    case Nt.Wd.fun{+w0}:
      first.big(Nt.Wd.fun{w0}, t, b, top, hi, end, no.to(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.fun{w0}, Nt.Wd.none{}), K.and.l(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.fun{w0}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.fun{w0}), b, top, hi, end), h)),
        size.to(Nt.Op.size.of(t, Nt.Wd.fun{w0}), b, top, hi, end, K.and.r(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.fun{w0}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.fun{w0}), b, top, hi, end), h)))
    case Nt.Wd.exp{+w0}:
      first.big(Nt.Wd.exp{w0}, t, b, top, hi, end, no.to(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.exp{w0}, Nt.Wd.none{}), K.and.l(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.exp{w0}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.exp{w0}), b, top, hi, end), h)),
        size.to(Nt.Op.size.of(t, Nt.Wd.exp{w0}), b, top, hi, end, K.and.r(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.exp{w0}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.exp{w0}), b, top, hi, end), h)))
    case Nt.Wd.none{}:
      first.big(Nt.Wd.none{}, t, b, top, hi, end, no.to(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.none{}, Nt.Wd.none{}), K.and.l(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.none{}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.none{}), b, top, hi, end), h)),
        size.to(Nt.Op.size.of(t, Nt.Wd.none{}), b, top, hi, end, K.and.r(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.none{}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.none{}), b, top, hi, end), h)))
    case Nt.Wd.hdr{+w0, +w1}:
      first.big(Nt.Wd.hdr{w0, w1}, t, b, top, hi, end, no.to(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.hdr{w0, w1}, Nt.Wd.none{}), K.and.l(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.hdr{w0, w1}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.hdr{w0, w1}), b, top, hi, end), h)),
        size.to(Nt.Op.size.of(t, Nt.Wd.hdr{w0, w1}), b, top, hi, end, K.and.r(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.hdr{w0, w1}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.hdr{w0, w1}), b, top, hi, end), h)))
    case Nt.Wd.adr{+w0}:
      first.big(Nt.Wd.adr{w0}, t, b, top, hi, end, no.to(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.adr{w0}, Nt.Wd.none{}), K.and.l(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.adr{w0}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.adr{w0}), b, top, hi, end), h)),
        size.to(Nt.Op.size.of(t, Nt.Wd.adr{w0}), b, top, hi, end, K.and.r(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.adr{w0}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.adr{w0}), b, top, hi, end), h)))
    case Nt.Wd.num{+w0}:
      first.big(Nt.Wd.num{w0}, t, b, top, hi, end, no.to(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.num{w0}, Nt.Wd.none{}), K.and.l(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.num{w0}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.num{w0}), b, top, hi, end), h)),
        size.to(Nt.Op.size.of(t, Nt.Wd.num{w0}), b, top, hi, end, K.and.r(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.num{w0}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.num{w0}), b, top, hi, end), h)))
    case Nt.Wd.arr{+w0, +w1, +w2, +w3}:
      first.big(Nt.Wd.arr{w0, w1, w2, w3}, t, b, top, hi, end, no.to(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.arr{w0, w1, w2, w3}, Nt.Wd.none{}), K.and.l(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.arr{w0, w1, w2, w3}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.arr{w0, w1, w2, w3}), b, top, hi, end), h)),
        size.to(Nt.Op.size.of(t, Nt.Wd.arr{w0, w1, w2, w3}), b, top, hi, end, K.and.r(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.arr{w0, w1, w2, w3}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.arr{w0, w1, w2, w3}), b, top, hi, end), h)))
    case Nt.Wd.flat{+w0, +w1}:
      first.big(Nt.Wd.flat{w0, w1}, t, b, top, hi, end, no.to(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.flat{w0, w1}, Nt.Wd.none{}), K.and.l(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.flat{w0, w1}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.flat{w0, w1}), b, top, hi, end), h)),
        size.to(Nt.Op.size.of(t, Nt.Wd.flat{w0, w1}), b, top, hi, end, K.and.r(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.flat{w0, w1}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.flat{w0, w1}), b, top, hi, end), h)))
    case Nt.Wd.slot{+w0, +w1}:
      first.big(Nt.Wd.slot{w0, w1}, t, b, top, hi, end, no.to(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.slot{w0, w1}, Nt.Wd.none{}), K.and.l(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.slot{w0, w1}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.slot{w0, w1}), b, top, hi, end), h)),
        size.to(Nt.Op.size.of(t, Nt.Wd.slot{w0, w1}), b, top, hi, end, K.and.r(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.slot{w0, w1}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.slot{w0, w1}), b, top, hi, end), h)))
    case Nt.Wd.raw{+w0}:
      first.big(Nt.Wd.raw{w0}, t, b, top, hi, end, no.to(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.raw{w0}, Nt.Wd.none{}), K.and.l(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.raw{w0}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.raw{w0}), b, top, hi, end), h)),
        size.to(Nt.Op.size.of(t, Nt.Wd.raw{w0}), b, top, hi, end, K.and.r(Bm.Is.no(Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.raw{w0}, Nt.Wd.none{})), Bm.Size.ok(Nt.Op.size.of(t, Nt.Wd.raw{w0}), b, top, hi, end), h)))
def cell.of(+t: Nt.Cell, +b: Nat, +ws: S.Ws(), +top: Nat, +lo: Nat, +hi: Nat, +end: Nat, h: S.Cell(t, b, ws, top, lo, hi, end)) -> Yes(Bm.Cell.ok(t, b, ws, top, lo, hi, end)):
  ((+l, +u), +f) = h
  K.and.i(Nat.is_le(lo, b) && Nat.is_lt(b, hi), Bm.First.ok(Nt.Mem.get(ws, b), t, b, top, hi, end), K.and.i(Nat.is_le(lo, b), Nat.is_lt(b, hi), l, K.le.lt(b, hi, u)), first.of(Nt.Mem.get(ws, b), t, b, top, hi, end, f))

def cell.to(+t: Nt.Cell, +b: Nat, +ws: S.Ws(), +top: Nat, +lo: Nat, +hi: Nat, +end: Nat, +h: Yes(Bm.Cell.ok(t, b, ws, top, lo, hi, end))) -> S.Cell(t, b, ws, top, lo, hi, end):
  +p = K.and.l(Nat.is_le(lo, b) && Nat.is_lt(b, hi), Bm.First.ok(Nt.Mem.get(ws, b), t, b, top, hi, end), h)
  ((K.and.l(Nat.is_le(lo, b), Nat.is_lt(b, hi), p), K.lt.le(b, hi, K.and.r(Nat.is_le(lo, b), Nat.is_lt(b, hi), p))), first.to(Nt.Mem.get(ws, b), t, b, top, hi, end, K.and.r(Nat.is_le(lo, b) && Nat.is_lt(b, hi), Bm.First.ok(Nt.Mem.get(ws, b), t, b, top, hi, end), h)))

def side.of(+t: Nt.Cell, +b: Nat, +ws: S.Ws(), +top: Nat, +lo: Nat, +hi: Nat, +end: Nat, h: Sp.Alt(S.Past(b, lo, hi), S.Cell(t, b, ws, top, lo, hi, end))) -> Yes(Bm.Past.ok(b, lo, hi) || Bm.Cell.ok(t, b, ws, top, lo, hi, end)):
  match h:
    case Inl{p}:
      or.l(Bm.Past.ok(b, lo, hi), Bm.Cell.ok(t, b, ws, top, lo, hi, end), past.of(b, lo, hi, p))
    case Inr{c}:
      or.r(Bm.Past.ok(b, lo, hi), Bm.Cell.ok(t, b, ws, top, lo, hi, end), cell.of(t, b, ws, top, lo, hi, end, c))

def side.to(+t: Nt.Cell, +b: Nat, +ws: S.Ws(), +top: Nat, +lo: Nat, +hi: Nat, +end: Nat, h: Sp.Alt(Yes(Bm.Past.ok(b, lo, hi)), Yes(Bm.Cell.ok(t, b, ws, top, lo, hi, end)))) -> Sp.Alt(S.Past(b, lo, hi), S.Cell(t, b, ws, top, lo, hi, end)):
  match h:
    case Inl{p}:
      Inl{past.to(b, lo, hi, p)}
    case Inr{c}:
      Inr{cell.to(t, b, ws, top, lo, hi, end, c)}

def word.no(w: Nt.Wd, +ws: S.Ws(), +top: Nat, +lo: Nat, +hi: Nat, +end: Nat, +e: {Nt.Test.run(Nt.Test.ptr{}, w, Nt.Wd.none{}) == Some{False{}} : Mb()}) -> Yes(Bm.Word.ok(w, ws, top, lo, hi, end)):
  match w:
    case Nt.Wd.ptr{+t, _, +b, _}:
      K.ft(Yes(Bm.Past.ok(b, lo, hi) || Bm.Cell.ok(t, b, ws, top, lo, hi, end)), K.some.inj(Bool, True{}, False{}, e))
    case Nt.Wd.ctor{+y0}:
      no.of(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.ctor{y0}, Nt.Wd.none{}), e)
    case Nt.Wd.odd{+y0}:
      no.of(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.odd{y0}, Nt.Wd.none{}), e)
    case Nt.Wd.lab{+y0}:
      no.of(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.lab{y0}, Nt.Wd.none{}), e)
    case Nt.Wd.rfl{}:
      no.of(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.rfl{}, Nt.Wd.none{}), e)
    case Nt.Wd.opq{}:
      no.of(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.opq{}, Nt.Wd.none{}), e)
    case Nt.Wd.nil{}:
      no.of(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.nil{}, Nt.Wd.none{}), e)
    case Nt.Wd.nat{+y0}:
      no.of(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.nat{y0}, Nt.Wd.none{}), e)
    case Nt.Wd.word{+y0, +w1}:
      no.of(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.word{y0, w1}, Nt.Wd.none{}), e)
    case Nt.Wd.u32{+y0}:
      no.of(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.u32{y0}, Nt.Wd.none{}), e)
    case Nt.Wd.fun{+y0}:
      no.of(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.fun{y0}, Nt.Wd.none{}), e)
    case Nt.Wd.exp{+y0}:
      no.of(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.exp{y0}, Nt.Wd.none{}), e)
    case Nt.Wd.none{}:
      no.of(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.none{}, Nt.Wd.none{}), e)
    case Nt.Wd.hdr{+y0, +w1}:
      no.of(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.hdr{y0, w1}, Nt.Wd.none{}), e)
    case Nt.Wd.fwd{+y0}:
      no.of(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.fwd{y0}, Nt.Wd.none{}), e)
    case Nt.Wd.adr{+y0}:
      no.of(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.adr{y0}, Nt.Wd.none{}), e)
    case Nt.Wd.num{+y0}:
      no.of(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.num{y0}, Nt.Wd.none{}), e)
    case Nt.Wd.arr{+y0, +w1, +w2, +w3}:
      no.of(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.arr{y0, w1, w2, w3}, Nt.Wd.none{}), e)
    case Nt.Wd.flat{+y0, +w1}:
      no.of(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.flat{y0, w1}, Nt.Wd.none{}), e)
    case Nt.Wd.slot{+y0, +w1}:
      no.of(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.slot{y0, w1}, Nt.Wd.none{}), e)
    case Nt.Wd.raw{+y0}:
      no.of(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.raw{y0}, Nt.Wd.none{}), e)
def word.of(+w: Nt.Wd, +ws: S.Ws(), +top: Nat, +lo: Nat, +hi: Nat, +end: Nat, h: S.Word.fine(w, ws, top, lo, hi, end)) -> Yes(Bm.Word.ok(w, ws, top, lo, hi, end)):
  match h:
    case Inl{e}:
      word.no(w, ws, top, lo, hi, end, e)
    case Inr{Tuple{+t, Tuple{+d, Tuple{+b, Tuple{+o, Tuple{+e, +c}}}}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, b, o}, e) : Yes(Bm.Word.ok(_, ws, top, lo, hi, end))
      side.of(t, b, ws, top, lo, hi, end, c)

def word.to(w: Nt.Wd, +ws: S.Ws(), +top: Nat, +lo: Nat, +hi: Nat, +end: Nat, +h: Yes(Bm.Word.ok(w, ws, top, lo, hi, end))) -> S.Word.fine(w, ws, top, lo, hi, end):
  match w:
    case Nt.Wd.ptr{+t, +d, +b, +o}:
      Inr{(t, (d, (b, (o, ({==}, side.to(t, b, ws, top, lo, hi, end, or.e(Bm.Past.ok(b, lo, hi), Bm.Cell.ok(t, b, ws, top, lo, hi, end), h)))))))}
    case Nt.Wd.ctor{+y0}:
      Inl{no.to(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.ctor{y0}, Nt.Wd.none{}), h)}
    case Nt.Wd.odd{+y0}:
      Inl{no.to(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.odd{y0}, Nt.Wd.none{}), h)}
    case Nt.Wd.lab{+y0}:
      Inl{no.to(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.lab{y0}, Nt.Wd.none{}), h)}
    case Nt.Wd.rfl{}:
      Inl{no.to(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.rfl{}, Nt.Wd.none{}), h)}
    case Nt.Wd.opq{}:
      Inl{no.to(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.opq{}, Nt.Wd.none{}), h)}
    case Nt.Wd.nil{}:
      Inl{no.to(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.nil{}, Nt.Wd.none{}), h)}
    case Nt.Wd.nat{+y0}:
      Inl{no.to(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.nat{y0}, Nt.Wd.none{}), h)}
    case Nt.Wd.word{+y0, +w1}:
      Inl{no.to(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.word{y0, w1}, Nt.Wd.none{}), h)}
    case Nt.Wd.u32{+y0}:
      Inl{no.to(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.u32{y0}, Nt.Wd.none{}), h)}
    case Nt.Wd.fun{+y0}:
      Inl{no.to(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.fun{y0}, Nt.Wd.none{}), h)}
    case Nt.Wd.exp{+y0}:
      Inl{no.to(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.exp{y0}, Nt.Wd.none{}), h)}
    case Nt.Wd.none{}:
      Inl{no.to(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.none{}, Nt.Wd.none{}), h)}
    case Nt.Wd.hdr{+y0, +w1}:
      Inl{no.to(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.hdr{y0, w1}, Nt.Wd.none{}), h)}
    case Nt.Wd.fwd{+y0}:
      Inl{no.to(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.fwd{y0}, Nt.Wd.none{}), h)}
    case Nt.Wd.adr{+y0}:
      Inl{no.to(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.adr{y0}, Nt.Wd.none{}), h)}
    case Nt.Wd.num{+y0}:
      Inl{no.to(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.num{y0}, Nt.Wd.none{}), h)}
    case Nt.Wd.arr{+y0, +w1, +w2, +w3}:
      Inl{no.to(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.arr{y0, w1, w2, w3}, Nt.Wd.none{}), h)}
    case Nt.Wd.flat{+y0, +w1}:
      Inl{no.to(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.flat{y0, w1}, Nt.Wd.none{}), h)}
    case Nt.Wd.slot{+y0, +w1}:
      Inl{no.to(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.slot{y0, w1}, Nt.Wd.none{}), h)}
    case Nt.Wd.raw{+y0}:
      Inl{no.to(Nt.Test.run(Nt.Test.ptr{}, Nt.Wd.raw{y0}, Nt.Wd.none{}), h)}
def pass.of(s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, h: S.Pass.fine(s, lo, hi, end)) -> Yes(Bm.Pass.ok(s, lo, hi, end)):
  match s:
    case S.Pass{+ws, +top, +x, +last}:
      word.of(Nt.Mem.get(ws, Bool.pick(Nat, last, S.Before(top), x)), ws, top, lo, hi, end, h)

def pass.to(s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, h: Yes(Bm.Pass.ok(s, lo, hi, end))) -> S.Pass.fine(s, lo, hi, end):
  match s:
    case S.Pass{+ws, +top, +x, +last}:
      word.to(Nt.Mem.get(ws, Bool.pick(Nat, last, S.Before(top), x)), ws, top, lo, hi, end, h)

# The steps
# ---------

def steps.of.if(b: Bool, +p: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, h: S.If(b, Sp.And(S.Pass.fine(s, lo, hi, end), S.Fine(p, S.Pass.step(s, lo, hi), lo, hi, end))),
  z: No(S.Pass.more(Bool.pick(S.Pass, b, S.Pass.steps(p, S.Pass.step(s, lo, hi), lo, hi), s))),
  ih: S.Fine(p, S.Pass.step(s, lo, hi), lo, hi, end) -> No(S.Pass.more(S.Pass.steps(p, S.Pass.step(s, lo, hi), lo, hi))) -> Yes(Bm.Steps.ok(p, S.Pass.step(s, lo, hi), lo, hi, end))) -> Yes(Bool.pick(Bool, b, Bm.Pass.ok(s, lo, hi, end) && Bm.Steps.ok(p, S.Pass.step(s, lo, hi), lo, hi, end), True{})):
  match b h:
    case True{} Tuple{+f, +g}:
      K.and.i(Bm.Pass.ok(s, lo, hi, end), Bm.Steps.ok(p, S.Pass.step(s, lo, hi), lo, hi, end), pass.of(s, lo, hi, end, f), ih(g)(z))
    case False{} _:
      {==}

def not.of(b: Bool, h: No(b)) -> Yes(Bool.not(b)):
  match b:
    case True{}:
      K.ft(Yes(False{}), h)
    case False{}:
      {==}

def not.to(b: Bool, h: Yes(Bool.not(b))) -> No(b):
  match b:
    case True{}:
      K.ff(No(True{}), h)
    case False{}:
      {==}

# FACT steps: such a scan passes the test
def steps.of(n: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, h: S.Fine(n, s, lo, hi, end), z: No(S.Pass.more(S.Pass.steps(n, s, lo, hi)))) -> Yes(Bm.Steps.ok(n, s, lo, hi, end)):
  match n:
    case 0n:
      not.of(S.Pass.more(s), z)
    case 1n+(+p):
      steps.of.if(S.Pass.more(s), p, s, lo, hi, end, h, z, f => g => steps.of(p, S.Pass.step(s, lo, hi), lo, hi, end, f, g))

def Ends(+n: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat) -> Data:
  Sp.And(No(S.Pass.more(S.Pass.steps(n, s, lo, hi))), S.Fine(n, s, lo, hi, end))

def steps.to.if(b: Bool, +p: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, +e: {S.Pass.more(s) == b : Bool}, +h: Yes(Bool.pick(Bool, b, Bm.Pass.ok(s, lo, hi, end) && Bm.Steps.ok(p, S.Pass.step(s, lo, hi), lo, hi, end), True{})),
  ih: Yes(Bm.Steps.ok(p, S.Pass.step(s, lo, hi), lo, hi, end)) -> Ends(p, S.Pass.step(s, lo, hi), lo, hi, end)) -> Sp.And(No(S.Pass.more(Bool.pick(S.Pass, b, S.Pass.steps(p, S.Pass.step(s, lo, hi), lo, hi), s))), S.If(b, Sp.And(S.Pass.fine(s, lo, hi, end), S.Fine(p, S.Pass.step(s, lo, hi), lo, hi, end)))):
  match b:
    case True{}:
      +g = ih(K.and.r(Bm.Pass.ok(s, lo, hi, end), Bm.Steps.ok(p, S.Pass.step(s, lo, hi), lo, hi, end), h))
      (K.p2.fst(No(S.Pass.more(S.Pass.steps(p, S.Pass.step(s, lo, hi), lo, hi))), S.Fine(p, S.Pass.step(s, lo, hi), lo, hi, end), g), (pass.to(s, lo, hi, end, K.and.l(Bm.Pass.ok(s, lo, hi, end), Bm.Steps.ok(p, S.Pass.step(s, lo, hi), lo, hi, end), h)),
        K.p2.snd(No(S.Pass.more(S.Pass.steps(p, S.Pass.step(s, lo, hi), lo, hi))), S.Fine(p, S.Pass.step(s, lo, hi), lo, hi, end), g)))
    case False{}:
      (e, Unit{})

# FACT ends: a scan that passes the test comes to its end, and each of its steps finds a word that it can take
def steps.to(n: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, h: Yes(Bm.Steps.ok(n, s, lo, hi, end))) -> Ends(n, s, lo, hi, end):
  match n:
    case 0n:
      (not.to(S.Pass.more(s), h), Unit{})
    case 1n+(+p):
      steps.to.if(S.Pass.more(s), p, s, lo, hi, end, {==}, h, g => steps.to(p, S.Pass.step(s, lo, hi), lo, hi, end, g))
