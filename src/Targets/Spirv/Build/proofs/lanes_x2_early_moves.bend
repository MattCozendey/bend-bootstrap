# X2: control before the slices: what a dispatch keeps
# ====================================================
#
# For ./lanes_x2_early.bend. A dispatch never changes the size of control, so what is true of all its words behind the machine at the start is true at the end. LEMMA tail: no slice has a changed word there, also when control ends before the
# last slice. LEMMA view: control of one slice gives the view of the first lane. LEMMAS on a view: count, memory, kept.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32.bend as U3
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Link/proofs/frames.bend as Lf
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slice_view.bend as Sv
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_first.bend as Fi
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as A
import ./lanes_boots_host.bend as Bh
import ./lanes_solo.bend as So
import ./lanes_first_rest.bend as Fr
import ./lanes_first_turn.bend as Ft
import ./lanes_solo_first.bend as Fs
import ./lanes_solo_early.bend as Es

def MU() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def Sized(+bs: Mm.Buffers, +z: U32) -> Data:
  {W.Size(bs, 0) == Some{z} : MU()}

# No word is there behind the size
# --------------------------------

def gone.of(b: MB(), +z: U32, +i: Nat, +s: {W.Size.of(b) == Some{z} : MU()}, +h: {U32.is_lt(Gr.U(i), z) == False{} : Bool}, +g: {U32.is_lt(Gr.U(i), 1073741824) == True{} : Bool}) -> {Maybe.bind(&2, Mm.Buffer, U32, b, c => Me.Read.of(c, Gr.U(i))) == None{} : MU()}:
  match b:
    case None{}:
      {==}
    case Some{+c}:
      %Equal.sym(Bool, U32.is_lt(Gr.U(i), 1073741824), True{}, g) : {Bool.pick(MU(), _ && U32.is_lt(Gr.U(i), Mm.Buffer.size(c)), Some{U32{Mm.Buffer.word(c, Gr.U(i))}}, None{}) == None{} : MU()}
      %Equal.sym(U32, Mm.Buffer.size(c), z, K.some.inj(U32, Mm.Buffer.size(c), z, s)) : {Bool.pick(MU(), U32.is_lt(Gr.U(i), _), Some{U32{Mm.Buffer.word(c, Gr.U(i))}}, None{}) == None{} : MU()}
      %Equal.sym(Bool, U32.is_lt(Gr.U(i), z), False{}, h) : {Bool.pick(MU(), _, Some{U32{Mm.Buffer.word(c, Gr.U(i))}}, None{}) == None{} : MU()}
      {==}

def gone(+bs: Mm.Buffers, +z: U32, +i: Nat, +s: Sized(bs, z), +h: Gc.Le(U32.to_nat(z), i), +f: {Nm.fits(Nu.n30(), i) == True{} : Bool}) -> {Me.Read(bs, 0, Gr.U(i)) == None{} : MU()}:
  +e : {U32.to_nat(Gr.U(i)) == i : Nat} = Nm.fits.eq(Nu.n32(), i, Nm.fits.more(Nu.n30(), 2n, i, f))
  gone.of(Mm.Buffers.at(bs, 0), z, i, s, (%Equal.sym(Bool, U32.is_lt(Gr.U(i), z), Nat.is_lt(U32.to_nat(Gr.U(i)), U32.to_nat(z)), Na.lt.to(Gr.U(i), z)) : {_ == False{} : Bool};
    %Equal.sym(Nat, U32.to_nat(Gr.U(i)), i, e) : {Nat.is_lt(_, U32.to_nat(z)) == False{} : Bool}; U3.lt.no(i, U32.to_nat(z), h)), Lf.lt.pow30(i, f))

def sub.most(o: Nat, n: Nat) -> Gc.Le(n, Nat.add(o, Nat.sub(n, o))):
  match o n:
    case 0n +n0:
      %Equal.sym(Nat, Nat.sub(n0, 0n), n0, K.sub.zero(n0)) : Gc.Le(n0, _)
      K.le.refl(n0)
    case 1n++p 0n:
      {==}
    case 1n++p 1n++q:
      sub.most(p, q)

def tail.at(b: Bool, +p: Nat, +o: Nat, +z: U32, +u: Mm.Buffers, +w: Mm.Buffers, +e: {Nat.is_lt(p, Nat.sub(U32.to_nat(z), o)) == b : Bool}, +su: Sized(u, z), +sw: Sized(w, z), +f: {Nm.fits(Nu.n30(), Nat.add(o, p)) == True{} : Bool}, h: S.Words.both(Nat.sub(U32.to_nat(z), o), u, 0, o, w, 0, o)) ->
  {Me.Read(u, 0, Gr.U(Nat.add(o, p))) == Me.Read(w, 0, Gr.U(Nat.add(o, p))) : MU()}:
  match b:
    case True{}:
      Bh.both.at(Nat.sub(U32.to_nat(z), o), p, u, 0, o, w, e, h)
    case False{}:
      +n = U32.to_nat(z)
      +l = {K.le.trans(n, Nat.add(o, Nat.sub(n, o)), Nat.add(o, p), sub.most(o, n), K.le.mono(o, Nat.sub(n, o), p, K.lt.not(p, Nat.sub(n, o), e))) : Gc.Le(n, Nat.add(o, p))}
      Equal.trans(MU(), Me.Read(u, 0, Gr.U(Nat.add(o, p))), None{}, Me.Read(w, 0, Gr.U(Nat.add(o, p))), gone(u, z, Nat.add(o, p), su, l, f), Equal.sym(MU(), Me.Read(w, 0, Gr.U(Nat.add(o, p))), None{}, gone(w, z, Nat.add(o, p), sw, l, f)))

def tail.to(k: Nat, +o: Nat, +z: U32, +u: Mm.Buffers, +w: Mm.Buffers, +su: Sized(u, z), +sw: Sized(w, z), +f: {Nm.fits(Nu.n30(), Nat.add(o, k)) == True{} : Bool}, +h: S.Words.both(Nat.sub(U32.to_nat(z), o), u, 0, o, w, 0, o)) -> S.Words.both(k, u, 0, o, w, 0, o):
  match k:
    case 0n:
      Unit{}
    case 1n++p:
      +g : {Nm.fits(Nu.n30(), Nat.add(o, p)) == True{} : Bool} = Nm.fits.le(Nu.n30(), Nat.add(o, p), Nat.add(o, 1n+p), Ft.less(o, p, Nat.add(o, 1n+p), K.le.refl(Nat.add(o, 1n+p))), f)
      (tail.at(Nat.is_lt(p, Nat.sub(U32.to_nat(z), o)), p, o, z, u, w, {==}, su, sw, g, h), tail.to(p, o, z, u, w, su, sw, g, h))

def most(+two: Nat) -> Gc.Le(Sl.Slice.links(two), Nat.mul(64n, Sl.Slice.size(two))):
  K.le.trans(Sl.Slice.links(two), Sl.Slice.size(two), Nat.mul(64n, Sl.Slice.size(two)), A.link.all(two), K.le.add(Sl.Slice.size(two), Nat.mul(63n, Sl.Slice.size(two))))

# LEMMA
def tail(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +f: A.Fits(two), h: Es.Same(two, u, w)) -> Fr.Tail(two, u, w):
  ((+z, (+s, +b)), +e) = h
  +o = Sl.Slice.links(two)
  tail.to(Nat.sub(Nat.mul(64n, Sl.Slice.size(two)), o), o, z, u, w, s, Equal.trans(MU(), W.Size(w, 0), W.Size(u, 0), Some{z}, Es.size(two, u, w, ((z, (s, b)), e)), s),
    (%Equal.sym(Nat, Nat.add(o, Nat.sub(Nat.mul(64n, Sl.Slice.size(two)), o)), Nat.mul(64n, Sl.Slice.size(two)), K.le.sub(o, Nat.mul(64n, Sl.Slice.size(two)), most(two))) : {Nm.fits(Nu.n30(), _) == True{} : Bool}; f), b)

# The words that are 0
# --------------------

def zero.by(b: Bool, +p: Nat, +n: Nat, +lo: Nat, +bs: Mm.Buffers, +e: {Nat.is_lt(p, lo) == b : Bool}, +h: {Nat.is_lt(p, n) == True{} : Bool}, +z: Fi.Blank(n, lo, bs)) -> Gc.Alt({Nat.is_lt(p, lo) == True{} : Bool}, Fi.IsZero(bs, p)):
  match b:
    case True{}:
      Inl{e}
    case False{}:
      Inr{Fi.blank.at(n, lo, bs, p, z, h, K.lt.not(p, lo, e))}

def blank.less(k: Nat, +n: Nat, +lo: Nat, +bs: Mm.Buffers, +le: Gc.Le(k, n), +z: Fi.Blank(n, lo, bs)) -> Fi.Blank(k, lo, bs):
  match k:
    case 0n:
      Unit{}
    case 1n++p:
      +h = {K.le.lt(p, n, le) : {Nat.is_lt(p, n) == True{} : Bool}}
      (zero.by(Nat.is_lt(p, lo), p, n, lo, bs, {==}, h, z), blank.less(p, n, lo, bs, K.lt.weak(p, n, h), z))

def lt.cut(o: Nat, +a: Nat, +b: Nat, h: {Nat.is_lt(Nat.add(o, a), Nat.add(o, b)) == True{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match o h:
    case 0n e:
      e
    case 1n++p e:
      lt.cut(p, a, b, e)

# a word p that has not changed
def zero.move(b: Bool, +p: Nat, +n: Nat, +o: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +e: {Nat.is_lt(p, o) == b : Bool}, +h: {Nat.is_lt(p, n) == True{} : Bool}, +s: S.Words.both(Nat.sub(n, o), u, 0, o, w, 0, o), x: Gc.Alt({Nat.is_lt(p, o) == True{} : Bool}, Fi.IsZero(u, p))) -> Gc.Alt({Nat.is_lt(p, o) == True{} : Bool}, Fi.IsZero(w, p)):
  match b x:
    case True{} _:
      Inl{e}
    case False{} Inl{l}:
      Inl{l}
    case False{} Inr{z}:
      +l = {K.lt.not(p, o, e) : Gc.Le(o, p)}
      +q = Nat.sub(p, o)
      +a = {K.le.sub(o, p, l) : {Nat.add(o, q) == p : Nat}}
      +c = {K.le.sub(o, n, K.le.trans(o, p, n, l, K.lt.weak(p, n, h))) : {Nat.add(o, Nat.sub(n, o)) == n : Nat}}
      +hq = {lt.cut(o, q, Nat.sub(n, o), (%Equal.sym(Nat, Nat.add(o, q), p, a) : {Nat.is_lt(_, Nat.add(o, Nat.sub(n, o))) == True{} : Bool}; %Equal.sym(Nat, Nat.add(o, Nat.sub(n, o)), n, c) : {Nat.is_lt(p, _) == True{} : Bool}; h)) : {Nat.is_lt(q, Nat.sub(n, o)) == True{} : Bool}}
      +r = {Bh.both.at(Nat.sub(n, o), q, u, 0, o, w, hq, s) : {Me.Read(u, 0, Gr.U(Nat.add(o, q))) == Me.Read(w, 0, Gr.U(Nat.add(o, q))) : MU()}}
      Inr{Equal.trans(MU(), Me.Read(w, 0, Gr.U(p)), Me.Read(u, 0, Gr.U(p)), Some{0}, Equal.sym(MU(), Me.Read(u, 0, Gr.U(p)), Me.Read(w, 0, Gr.U(p)), (%a : {Me.Read(u, 0, Gr.U(_)) == Me.Read(w, 0, Gr.U(_)) : MU()}; r)), z)}

def blank.move(k: Nat, +n: Nat, +o: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +le: Gc.Le(k, n), +s: S.Words.both(Nat.sub(n, o), u, 0, o, w, 0, o), z: Fi.Blank(k, o, u)) -> Fi.Blank(k, o, w):
  match k z:
    case 0n _:
      Unit{}
    case 1n++p Tuple{x, rest}:
      +h = {K.le.lt(p, n, le) : {Nat.is_lt(p, n) == True{} : Bool}}
      (zero.move(Nat.is_lt(p, o), p, n, o, u, w, {==}, h, s, x), blank.move(p, n, o, u, w, K.lt.weak(p, n, h), s, rest))

# the lane saves its registers
def zero.saves(b: Bool, +p: Nat, +o: Nat, +y: S.Cpu, +w: Mm.Buffers, +e: {Nat.is_lt(p, o) == b : Bool}, +ho: Gc.Le(12n, o), +f: S.Yes(Nm.fits(Nu.n32(), p)), +g: Fs.Wrote5(y, w), x: Gc.Alt({Nat.is_lt(p, o) == True{} : Bool}, Fi.IsZero(w, p))) -> Gc.Alt({Nat.is_lt(p, o) == True{} : Bool}, Fi.IsZero(Fs.Saves(y, w), p)):
  match b x:
    case True{} _:
      Inl{e}
    case False{} Inl{l}:
      Inl{l}
    case False{} Inr{z}:
      +u = Fs.Saves(y, w)
      Inr{Equal.trans(MU(), Me.Read(u, 0, Gr.U(p)), Me.Read(w, 0, Gr.U(p)), Some{0}, Equal.sym(MU(), Me.Read(w, 0, Gr.U(p)), Me.Read(u, 0, Gr.U(p)), Fs.far(y, w, Gr.U(p), Ft.no.lt(p, 12n, f, {==}, K.le.trans(12n, o, p, ho, K.lt.not(p, o, e))), g)), z)}

def blank.saves(k: Nat, +n: Nat, +o: Nat, +y: S.Cpu, +w: Mm.Buffers, +le: Gc.Le(k, n), +f: S.Yes(Nm.fits(Nu.n32(), n)), +ho: Gc.Le(12n, o), +g: Fs.Wrote5(y, w), z: Fi.Blank(k, o, w)) -> Fi.Blank(k, o, Fs.Saves(y, w)):
  match k z:
    case 0n _:
      Unit{}
    case 1n++p Tuple{x, rest}:
      +l = {K.lt.weak(p, n, K.le.lt(p, n, le)) : Gc.Le(p, n)}
      (zero.saves(Nat.is_lt(p, o), p, o, y, w, {==}, ho, Nm.fits.le(Nu.n32(), p, n, l, f), g, x), blank.saves(p, n, o, y, w, l, f, ho, g, rest))

# The view of one slice
# ---------------------

def there(n: Nat, +bs: Mm.Buffers, +two: Nat, +z: U32, +s: Sized(bs, z), +le: Gc.Le(Sl.Slice.size(two), U32.to_nat(z)), +small: {Nm.fits(Nu.n30(), Sl.Slice.size(two)) == True{} : Bool}, +hn: Gc.Le(n, Sl.Slice.size(two))) -> Sv.Words.there(n, bs, Gr.U(0n)):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +sz = Sl.Slice.size(two)
      +l = {K.lt.weak(p, sz, K.le.lt(p, sz, hn)) : Gc.Le(p, sz)}
      +fi = {Nm.fits.le(Nu.n30(), p, sz, l, small) : {Nm.fits(Nu.n30(), p) == True{} : Bool}}
      +e : {U32.to_nat(Gr.U(p)) == p : Nat} = Nm.fits.eq(Nu.n32(), p, Nm.fits.more(Nu.n30(), 2n, p, fi))
      +i = {(%Equal.sym(Bool, U32.is_lt(Gr.U(p), z), Nat.is_lt(U32.to_nat(Gr.U(p)), U32.to_nat(z)), Na.lt.to(Gr.U(p), z)) : {_ == True{} : Bool};
        %Equal.sym(Nat, U32.to_nat(Gr.U(p)), p, e) : {Nat.is_lt(_, U32.to_nat(z)) == True{} : Bool}; K.le.lt(p, U32.to_nat(z), K.le.trans(1n+p, sz, U32.to_nat(z), hn, le))) : {U32.is_lt(Gr.U(p), z) == True{} : Bool}}
      ((%Equal.sym(U32, U32.add(Gr.U(0n), Gr.U(p)), Gr.U(Nat.add(0n, p)), Gr.add.nat(0n, p)) : Sigma<&2, &2, U32, x => {Me.Read(bs, 0, _) == Some{x} : MU()}>; Fi.read.of(Mm.Buffers.at(bs, 0), z, p, s, i, Lf.lt.pow30(p, fi))),
        there(p, bs, two, z, s, le, small, l))

# LEMMA
def view(+bs: Mm.Buffers, +two: Nat, +f: A.Fits(two), h: So.Roomy(two, bs)) -> S.View.of(bs, 0n, two, Fi.Slice(bs, 0n, two)):
  (+z, (+s, +le)) = h
  +sz = Sl.Slice.size(two)
  +small = {Fi.size.fits(Nu.n30(), two, f) : {Nm.fits(Nu.n30(), sz) == True{} : Bool}}
  Sv.view(bs, Gr.U(0n), sz, Nm.fits.more(Nu.n30(), 2n, sz, small), small, there(sz, bs, two, z, s, le, small, K.le.refl(sz)))

# What is true of control is true of its view
# -------------------------------------------

def word(+two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +i: Nat, +x: U32, +h: S.View.of(bs, 0n, two, v), +l: Gc.Le(1n+i, 128n), c: S.Control.is(bs, Gr.U(i), x)) -> S.Control.is(v, Gr.U(i), x):
  Equal.trans(MU(), Me.Read(v, 0, Gr.U(i)), Me.Read(bs, 0, Gr.U(i)), Some{x}, Ft.inside(v, bs, Sl.Slice.size(two), i, K.le.lt(i, Sl.Slice.size(two), K.le.trans(1n+i, 128n, Sl.Slice.size(two), l, {==})), h), c)

def shared(+two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, h: S.View.of(bs, 0n, two, v)) -> Sc.Shared.same(v, bs):
  (_, (_, s)) = h
  s

def count(+two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +h: S.View.of(bs, 0n, two, v), +q: Sc.Shared.same(v, bs), c: B.Count.zero(bs)) -> B.Count.zero(v):
  match q c:
    case _ Inl{z}:
      Inl{word(two, v, bs, 40n, 0, h, {==}, z)}
    case Tuple{+q1, Tuple{+q2, _}} Inr{Tuple{z, Tuple{m, a}}}:
      Inr{(word(two, v, bs, 54n, G.Start.bytes(), h, {==}, z), ((%Equal.sym(MB(), Mm.Buffers.at(v, 1), Mm.Buffers.at(bs, 1), q1) : {Maybe.bind(&2, Mm.Buffer, U32, _, c => Me.Read.of(c, 128)) == Some{0} : MU()}; m), Bh.arrays.there(bs, v, q2, a)))}

def memory(+v: Mm.Buffers, +bs: Mm.Buffers, q: Sc.Shared.same(v, bs), m: B.Memory(bs)) -> B.Memory(v):
  (+q1, _) = q
  Bh.memory.size(v, bs, Equal.cong(MB(), MU(), m => W.Size.of(m), Mm.Buffers.at(v, 1), Mm.Buffers.at(bs, 1), q1), m)

def kept(+keep: Bool, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +h: S.View.of(bs, 0n, two, v), k: B.Kept(keep, bs)) -> B.Kept(keep, v):
  match k:
    case Inl{e}:
      Inl{e}
    case Inr{z}:
      Inr{word(two, v, bs, 5n, 0, h, {==}, z)}
