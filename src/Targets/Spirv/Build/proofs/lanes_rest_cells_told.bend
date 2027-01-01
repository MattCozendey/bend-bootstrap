# The buffers have the words that more than one lane reads, after a turn of one lane
# ==================================================================================
#
# For Told.law of ./lanes_rest_cells.bend. A word of a record that the turn wrote, of a new shown cell or of a new note comes from the owner. Any other one is in no place where the lane may write, so it is as before in the memory and in the buffer 1.
# In the memory a write behind its end may put a raw word in between, which says nothing: there the buffer only needs to have the word.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32.bend as Uu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/turn_touches.bend as Tt
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/zones.bend as Zo
import ../../Link/proofs/refs.bend as Rf
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_words.bend as Lw
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_apart.bend as Ap
import ./lanes_now.bend as N
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_saved_memory.bend as Me2
import ./lanes_rest.bend as Re
import ./lanes_rest_ahead.bend as Wh
import ./lanes_rest_cells.bend as Ce
import ./lanes_rest_real.bend as R
import ./lanes_rest_view.bend as V

def Spots() -> Data:
  List<&2, Gc.Spot>

def Mem() -> Data:
  List<&2, Nt.Wd>

def Mw() -> Data:
  Maybe<&2, Nt.Wd>

def Mu() -> Data:
  Maybe<&2, U32>

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def app(xs: Spots(), ys: Spots()) -> Spots():
  List.append(&2, Gc.Spot, xs, ys)

# The word in the memory
# ----------------------

# q2 is q, or a write behind the end put a word there that says nothing
def Kept(+q: Mw(), +q2: Mw()) -> Data:
  Gc.Alt({q2 == q : Mw()}, Gc.And({q == None{} : Mw()}, {q2 == Some{Nt.Wd.raw{Nil{}}} : Mw()}))

def set.kept(m: Mem(), i: Nat, a: Nat, +w: Nt.Wd, ne: No(Nat.is_eq(i, a))) -> Kept(Nt.Wds.get(m, a), Nt.Wds.get(Nt.Wds.set(m, i, w), a)):
  match m i a ne:
    case Nil{} 0n 0n ne:
      K.ft(Kept(None{}, Some{w}), ne)
    case Nil{} 0n 1n+_ _:
      Inl{{==}}
    case Nil{} 1n+_ 0n _:
      Inr{({==}, {==})}
    case Nil{} 1n+p 1n+b ne:
      set.kept(Nil{}, p, b, w, ne)
    case Con{+x, _} 0n 0n ne:
      K.ft(Kept(Some{x}, Some{w}), ne)
    case Con{_, _} 0n 1n+_ _:
      Inl{{==}}
    case Con{_, _} 1n+_ 0n _:
      Inl{{==}}
    case Con{_, rest} 1n+p 1n+b ne:
      set.kept(rest, p, b, w, ne)

def kept.trans(+q1: Mw(), +q2: Mw(), +q3: Mw(), h: Kept(q1, q2), g: Kept(q2, q3)) -> Kept(q1, q3):
  match h g:
    case Inl{e} Inl{f}:
      Inl{Equal.trans(Mw(), q3, q2, q1, f, e)}
    case Inl{e} Inr{Tuple{c, d}}:
      Inr{(Equal.trans(Mw(), q1, q2, None{}, Equal.sym(Mw(), q2, q1, e), c), d)}
    case Inr{Tuple{a, b}} Inl{f}:
      Inr{(a, Equal.trans(Mw(), q3, q2, Some{Nt.Wd.raw{Nil{}}}, f, b))}
    case Inr{Tuple{a, _}} Inr{Tuple{_, d}}:
      Inr{(a, d)}

def ne.of(+x: Nat, +a: Nat, h: Gc.Alt(Gc.Le(1n+a, x), Gc.Le(1n+x, a))) -> No(Nat.is_eq(x, a)):
  match h:
    case Inl{e}:
      M.ne.gt(x, a, e)
    case Inr{e}:
      K.lt.ne(x, a, K.le.lt(x, a, e))

def puts.kept(vs: List<&2, S.Put>, +m: Mem(), +ls: Spots(), +a: Nat, +h: Hp.Spots.apart(ls, a, 1n), g: S.Puts.in(vs, ls)) -> Kept(Nt.Wds.get(m, a), Nt.Wds.get(S.Puts.on(vs, m), a)):
  match vs g:
    case Nil{} _:
      Inl{{==}}
    case Con{S.Put{+x, +w}, +rest} Tuple{p, r}:
      kept.trans(Nt.Wds.get(m, a), Nt.Wds.get(Nt.Wds.set(m, x, w), a), Nt.Wds.get(S.Puts.on(rest, Nt.Wds.set(m, x, w)), a), set.kept(m, x, a, w, ne.of(x, a, Ap.in.apart(ls, x, a, 1n, h, p))), puts.kept(rest, Nt.Wds.set(m, x, w), ls, a, h, r))

def wrote.kept(+m: Mem(), +m2: Mem(), +ls: Spots(), +a: Nat, +h: Hp.Spots.apart(ls, a, 1n), w: S.Wrote(m, m2, ls)) -> Kept(Nt.Wds.get(m, a), Nt.Wds.get(m2, a)):
  match w:
    case Tuple{+vs, Tuple{+e, g}}:
      %Equal.sym(Mem(), m2, S.Puts.on(vs, m), e) : Kept(Nt.Wds.get(m, a), Nt.Wds.get(_, a))
      puts.kept(vs, m, ls, a, h, g)

# The word in the buffer
# ----------------------

def has.moved(+n: Lr.Nums, +ms: Lw.Marks(), +w0: Nt.Wd, +u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, s0: Sp.Same(u, w, 1, Ls.At(a)), s1: Sp.Same(u, w, 1, U32.add(Ls.At(a), 1)), h: Lw.Has(n, ms, w0, u, 1, a)) -> Lw.Has(n, ms, w0, w, 1, a):
  match s0 s1 h:
    case Tuple{e0, _} Tuple{e1, _} Tuple{+lo, Tuple{+hi, Tuple{i, Tuple{r0, r1}}}}:
      (lo, (hi, (i, (Equal.trans(Mu(), Me.Read(w, 1, Ls.At(a)), Me.Read(u, 1, Ls.At(a)), Some{lo}, e0, r0), Equal.trans(Mu(), Me.Read(w, 1, U32.add(Ls.At(a), 1)), Me.Read(u, 1, U32.add(Ls.At(a), 1)), Some{hi}, e1, r1)))))

def told.moved(q: Mw(), +n: Lr.Nums, +ms: Lw.Marks(), +u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, +s0: Sp.Same(u, w, 1, Ls.At(a)), +s1: Sp.Same(u, w, 1, U32.add(Ls.At(a), 1)), h: Se.Word.told(q, n, ms, u, a)) -> Se.Word.told(q, n, ms, w, a):
  match q h:
    case None{} _:
      Unit{}
    case Some{+w0} h:
      has.moved(n, ms, w0, u, w, a, s0, s1, h)

def told.kept(+q: Mw(), +q2: Mw(), +n: Lr.Nums, +ms: Lw.Marks(), +u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, k: Kept(q, q2), +s0: Sp.Same(u, w, 1, Ls.At(a)), +s1: Sp.Same(u, w, 1, U32.add(Ls.At(a), 1)), r: Lw.Has(n, ms, Nt.Wd.raw{Nil{}}, w, 1, a), h: Se.Word.told(q, n, ms, u, a)) -> Se.Word.told(q2, n, ms, w, a):
  match k:
    case Inl{e}:
      %Equal.sym(Mw(), q2, q, e) : Se.Word.told(_, n, ms, w, a)
      told.moved(q, n, ms, u, w, a, s0, s1, h)
    case Inr{Tuple{_, d}}:
      %Equal.sym(Mw(), q2, Some{Nt.Wd.raw{Nil{}}}, d) : Se.Word.told(_, n, ms, w, a)
      r

# Halves
# ------

def half.up(n: Nat) -> Gc.Le(n, 1n+Nat.double(Q.half(n))):
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+m:
      half.up(m)

def half.low(n: Nat) -> Gc.Le(Nat.double(Q.half(n)), n):
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+m:
      half.low(m)

def half.is(+x: U32) -> {U32.to_nat(U32.shrn(x, 1n)) == Q.half(U32.to_nat(x)) : Nat}:
  +n = U32.to_nat(x)
  +f = Na.to.fits(x)
  %Na.from.to(x) : {U32.to_nat(U32.shrn(_, 1n)) == Q.half(n) : Nat}
  %Equal.sym(U32, U32.shrn(U32.from_nat(n), 1n), U32.from_nat(Q.half(n)), Uu.shr.half(n, f)) : {U32.to_nat(_) == Q.half(n) : Nat}
  Uu.to.from(Q.half(n), Q.half.fits(n, Nu.n31(), f))

# how many words of 64 bits the buffer has
def Words(+n: U32) -> Nat:
  U32.to_nat(U32.shrn(n, 1n))

def words.low(+n: U32) -> Gc.Le(Nat.double(Words(n)), U32.to_nat(n)):
  %Equal.sym(Nat, Words(n), Q.half(U32.to_nat(n)), half.is(n)) : Gc.Le(Nat.double(_), U32.to_nat(n))
  half.low(U32.to_nat(n))

# the two halves of the word a are before the end
def in.end(+a: Nat, +p: Nat, +h: Nat, +n: Nat, +l: Gc.Le(1n+a, h), +k: Gc.Le(1n+p, 2n), +e: Gc.Le(Nat.double(h), n)) -> Gc.Le(1n+Nat.add(Nat.double(a), p), n):
  Li.le([a, p, h, n], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{2n}}, Li.Two{Li.E.d{Li.E.v{2n}}, Li.E.v{3n}}],
    Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{1n}}}, Li.E.v{3n}, (l, (l, (k, (e, Unit{})))), {==})

def fits.end(+k: Nat, +n: U32, +l: Gc.Le(1n+k, U32.to_nat(n))) -> Fn.Fits(k):
  Nm.fits.le(Nu.n32(), k, U32.to_nat(n), K.le.trans(k, 1n+k, U32.to_nat(n), K.le.succ(k, k, K.le.refl(k)), l), Fn.to.fits(n))

# There is a word at each of them
# -------------------------------

def lt.u(+k: Nat, +x: U32, +f: Fn.Fits(k), +l: Gc.Le(1n+k, U32.to_nat(x))) -> {U32.is_lt(Gr.U(k), x) == True{} : Bool}:
  %Equal.sym(U32, x, Gr.U(U32.to_nat(x)), Fn.of(x)) : {U32.is_lt(Gr.U(k), _) == True{} : Bool}
  Fn.lt.yes(k, U32.to_nat(x), f, Fn.to.fits(x), l)

# the size that a buffer has at most, which Me.Has asks for too
def Most(+n: U32) -> Data:
  Gc.Le(U32.to_nat(n), 1073741824n)

def most.is() -> {1073741824n == U32.to_nat(1073741824) : Nat}:
  {==}

def there(+w: Mm.Buffers, +n: U32, +k: Nat, +sz: {W.Size(w, 1) == Some{n} : Mu()}, +mo: Most(n), +l: Gc.Le(1n+k, U32.to_nat(n))) -> W.In(w, 1, Gr.U(k)):
  +f = fits.end(k, n, l)
  (n, (sz, K.and.i(U32.is_lt(Gr.U(k), 1073741824), U32.is_lt(Gr.U(k), n), lt.u(k, 1073741824, f, K.le.trans(1n+k, U32.to_nat(n), U32.to_nat(1073741824), l, (%most.is() : Gc.Le(U32.to_nat(n), _); mo))), lt.u(k, n, f, l))))

def one.u(+a: Nat) -> {Gr.U(Nat.add(Nat.double(a), 1n)) == U32.add(Ls.At(a), 1) : U32}:
  %K.add.comm(1n, Nat.double(a)) : {Gr.U(_) == U32.add(Ls.At(a), 1) : U32}
  Equal.sym(U32, U32.add(Ls.At(a), 1), Gr.U(1n+Nat.double(a)), Ls.at.next.u(a))

def none.u(+a: Nat) -> {Gr.U(Nat.add(Nat.double(a), 0n)) == Ls.At(a) : U32}:
  %Equal.sym(Nat, Nat.add(Nat.double(a), 0n), Nat.double(a), K.add.zero(Nat.double(a))) : {Gr.U(_) == Ls.At(a) : U32}
  Equal.sym(U32, Ls.At(a), Gr.U(Nat.double(a)), Ls.at.u(a))

def raw(+nn: Lr.Nums, +ms: Lw.Marks(), +w: Mm.Buffers, +n: U32, +a: Nat, +sz: {W.Size(w, 1) == Some{n} : Mu()}, +mo: Most(n), +l: Gc.Le(1n+a, Words(n))) -> Lw.Has(nn, ms, Nt.Wd.raw{Nil{}}, w, 1, a):
  Rf.has.raw.nil(Lw.Marked(nn, ms), w, 1, a, (%none.u(a) : W.In(w, 1, _); there(w, n, Nat.add(Nat.double(a), 0n), sz, mo, in.end(a, 0n, Words(n), U32.to_nat(n), l, {==}, words.low(n)))),
    (%one.u(a) : W.In(w, 1, _); there(w, n, Nat.add(Nat.double(a), 1n), sz, mo, in.end(a, 1n, Words(n), U32.to_nat(n), l, {==}, words.low(n)))))

# No zone of the turn has it
# --------------------------

def or.l(a: Bool, +b: Bool, h: No(a || b)) -> No(a):
  match a h:
    case True{} h:
      K.ft(No(True{}), h)
    case False{} _:
      {==}

def or.r(a: Bool, +b: Bool, h: No(a || b)) -> No(b):
  match a h:
    case True{} h:
      K.ft(No(b), h)
    case False{} h:
      h

def have.app(xs: Zo.Zones(), +ys: Zo.Zones(), +t: T.Touch, h: No(Zo.Zones.have(xs, t)), +g: No(Zo.Zones.have(ys, t))) -> No(Zo.Zones.have(List.append(&2, Zo.Zone, xs, ys), t)):
  match xs h:
    case Nil{} _:
      g
    case Con{+z, +rest} +h:
      Me2.or.no(Zo.Zone.has(z, t), Zo.Zones.have(List.append(&2, Zo.Zone, rest, ys), t), or.l(Zo.Zone.has(z, t), Zo.Zones.have(rest, t), h), have.app(rest, ys, t, or.r(Zo.Zone.has(z, t), Zo.Zones.have(rest, t), h), g))

def free.arrays(l: Nat) -> V.Free(Sa.Arrays(l), 1):
  match l:
    case 0n:
      ({==}, Unit{})
    case 1n+_:
      Unit{}

# each record is in the memory, and the half is one of its own
def Recs.in(rs: Re.Recs(), +hi: Nat) -> Data:
  match rs:
    case Nil{}:
      Unit
    case Con{Re.Rec{+id, +i, _}, rest}:
      Gc.And(Gc.And(Gc.Le(Nat.add(6n, id), hi), Gc.Le(1n+U32.to_nat(i), 12n)), Recs.in(rest, hi))

def rec.end(+id: Nat, +i: Nat, +hi: Nat, +n: Nat, +a: Gc.Le(Nat.add(6n, id), hi), +b: Gc.Le(1n+i, 12n), +e: Gc.Le(Nat.double(hi), n)) -> Gc.Le(1n+Nat.add(Nat.double(id), i), n):
  Li.le([id, i, hi, n], [Li.Two{Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{12n}}, Li.Two{Li.E.d{Li.E.v{2n}}, Li.E.v{3n}}],
    Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{1n}}}, Li.E.v{3n}, (a, (a, (b, (e, Unit{})))), {==})

# where the half i of the record stands
def rec.at(+id: Nat, +i: U32, +n: U32, +l: Gc.Le(1n+Nat.add(Nat.double(id), U32.to_nat(i)), U32.to_nat(n))) -> {U32.to_nat(U32.add(Ls.At(id), i)) == Nat.add(Nat.double(id), U32.to_nat(i)) : Nat}:
  +k = Nat.add(Nat.double(id), U32.to_nat(i))
  %Equal.sym(U32, Ls.At(id), Gr.U(Nat.double(id)), Ls.at.u(id)) : {U32.to_nat(U32.add(_, i)) == k : Nat}
  %Equal.sym(U32, i, Gr.U(U32.to_nat(i)), Fn.of(i)) : {U32.to_nat(U32.add(Gr.U(Nat.double(id)), _)) == k : Nat}
  %Gr.nat(Nat.double(id), U32.to_nat(i)) : {U32.to_nat(_) == k : Nat}
  Fn.to(k, fits.end(k, n, l))

def rec.before(+a: Nat, +p: Nat, +s: Nat, +id: Nat, +i: Nat, +l: Gc.Le(1n+a, Nat.add(s, id)), +k: Gc.Le(1n+p, 2n), +h: Gc.Le(Nat.double(s), i)) -> Gc.Le(1n+Nat.add(Nat.double(a), p), Nat.add(Nat.double(id), i)):
  Li.le([a, p, s, id, i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{2n}}, Li.Two{Li.E.d{Li.E.v{2n}}, Li.E.v{4n}}],
    Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{1n}}}, Li.E.a{Li.E.d{Li.E.v{3n}}, Li.E.v{4n}}, (l, (l, (k, (h, Unit{})))), {==})

def rec.behind(+a: Nat, +p: Nat, +s: Nat, +id: Nat, +i: Nat, +l: Gc.Le(1n+Nat.add(s, id), a), +h: Gc.Le(i, 1n+Nat.double(s))) -> Gc.Le(Nat.add(Nat.add(Nat.double(id), i), 1n), Nat.add(Nat.double(a), p)):
  Li.le([a, p, s, id, i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}, Li.E.v{0n}}, Li.Two{Li.E.v{4n}, Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{2n}}}}],
    Li.E.a{Li.E.a{Li.E.d{Li.E.v{3n}}, Li.E.v{4n}}, Li.E.k{1n}}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{1n}}, (l, (l, (h, Unit{}))), {==})

def half.i(+i: U32) -> Gc.Le(U32.to_nat(i), 1n+Nat.double(Words(i))):
  %Equal.sym(Nat, Words(i), Q.half(U32.to_nat(i)), half.is(i)) : Gc.Le(U32.to_nat(i), 1n+Nat.double(_))
  half.up(U32.to_nat(i))

def rec.no.of(+a: Nat, +p: Nat, +id: Nat, +i: U32, +k: Gc.Le(1n+p, 2n), h: Gc.Alt(Gc.Le(1n+a, Nat.add(Words(i), id)), Gc.Le(1n+Nat.add(Words(i), id), a))) ->
  No(Nat.is_le(Nat.add(Nat.double(id), U32.to_nat(i)), Nat.add(Nat.double(a), p)) && Nat.is_lt(Nat.add(Nat.double(a), p), Nat.add(Nat.add(Nat.double(id), U32.to_nat(i)), 1n))):
  match h:
    case Inl{+l}:
      Me2.and.l(Nat.is_le(Nat.add(Nat.double(id), U32.to_nat(i)), Nat.add(Nat.double(a), p)), Nat.is_lt(Nat.add(Nat.double(a), p), Nat.add(Nat.add(Nat.double(id), U32.to_nat(i)), 1n)),
        Me2.no.le(Nat.add(Nat.double(id), U32.to_nat(i)), Nat.add(Nat.double(a), p), rec.before(a, p, Words(i), id, U32.to_nat(i), l, k, words.low(i))))
    case Inr{+l}:
      Me2.and.r(Nat.is_le(Nat.add(Nat.double(id), U32.to_nat(i)), Nat.add(Nat.double(a), p)), Nat.is_lt(Nat.add(Nat.double(a), p), Nat.add(Nat.add(Nat.double(id), U32.to_nat(i)), 1n)),
        Me2.no.lt(Nat.add(Nat.double(a), p), Nat.add(Nat.add(Nat.double(id), U32.to_nat(i)), 1n), rec.behind(a, p, Words(i), id, U32.to_nat(i), l, half.i(i))))

def rec.no(+a: Nat, +p: Nat, +id: Nat, +i: U32, +j: Nat, +t: Nat, +k: Gc.Le(1n+p, 2n), +ej: {j == Nat.add(Nat.double(a), p) : Nat}, +et: {t == Nat.add(Nat.double(id), U32.to_nat(i)) : Nat}, h: Gc.Alt(Gc.Le(1n+a, Nat.add(Words(i), id)), Gc.Le(1n+Nat.add(Words(i), id), a))) ->
  No(Nat.is_le(t, j) && Nat.is_lt(j, Nat.add(t, 1n))):
  %Equal.sym(Nat, j, Nat.add(Nat.double(a), p), ej) : No(Nat.is_le(t, _) && Nat.is_lt(_, Nat.add(t, 1n)))
  %Equal.sym(Nat, t, Nat.add(Nat.double(id), U32.to_nat(i)), et) : No(Nat.is_le(_, Nat.add(Nat.double(a), p)) && Nat.is_lt(Nat.add(Nat.double(a), p), Nat.add(_, 1n)))
  rec.no.of(a, p, id, i, k, h)

def recs.free(rs: Re.Recs(), +a: Nat, +p: Nat, +j: U32, +n: U32, +k: Gc.Le(1n+p, 2n), +ej: {U32.to_nat(j) == Nat.add(Nat.double(a), p) : Nat}, i: Recs.in(rs, Words(n)), h: Hp.Spots.apart(Re.Rec.spots(rs), a, 1n)) -> No(Zo.Zones.have(Re.Rec.zones(rs), T.Touch{True{}, 1, j})):
  match rs i h:
    case Nil{} _ _:
      {==}
    case Con{Re.Rec{+id, +i, _}, +rest} Tuple{Tuple{+x, +y}, r} Tuple{q, t}:
      +at = U32.to_nat(U32.add(Ls.At(id), i))
      Me2.or.no(Zo.Zone.has(Zo.Zone{True{}, 1, at, 1n}, T.Touch{True{}, 1, j}), Zo.Zones.have(Re.Rec.zones(rest), T.Touch{True{}, 1, j}),
        rec.no(a, p, id, i, U32.to_nat(j), at, k, ej, rec.at(id, i, n, rec.end(id, U32.to_nat(i), Words(n), U32.to_nat(n), x, y, words.low(n))), q), recs.free(rest, a, p, j, n, k, ej, r, t))

# LEMMA. The halves of a word that is in none of the places are as before
def half.same(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +n: U32, +a: Nat, +p: Nat, +keep: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w), +k: Gc.Le(1n+p, 2n), +e: Gc.Le(1n+a, Words(n)), +ri: Recs.in(rs, Words(n)),
  +h1: Hp.Spots.apart(Re.Own.all(N.Cells.lanes(cs), l, N.Prog.layout(g)), a, 1n), +h2: Hp.Spots.apart(gone, a, 1n), +h3: Hp.Spots.apart(Re.Rec.spots(rs), a, 1n)) -> Sp.Same(u, w, 1, Gr.U(Nat.add(Nat.double(a), p))):
  +two = N.Prog.two(g)
  +at = Nat.mul(l, Sl.Slice.size(two))
  +own = Re.Own.all(N.Cells.lanes(cs), l, N.Prog.layout(g))
  +j = Gr.U(Nat.add(Nat.double(a), p))
  +t = {T.Touch{True{}, 1, j} : T.Touch}
  +ej = Fn.to(Nat.add(Nat.double(a), p), fits.end(Nat.add(Nat.double(a), p), n, in.end(a, p, Words(n), U32.to_nat(n), e, k, words.low(n))))
  +z1 = List.append(&2, Zo.Zone, Sa.Spots(gone), Sa.Spots(own))
  +z2 = List.append(&2, Zo.Zone, Sa.Arrays(l), z1)
  +z3 = List.append(&2, Zo.Zone, Re.Rec.zones(rs), z2)
  Pl.keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w, 1, j, have.app(Sa.Control(at, two), List.append(&2, Zo.Zone, Re.Link.zones(ls, at, two), z3), t, V.free.none(Sa.Control(at, two), 1, j, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))),
    have.app(Re.Link.zones(ls, at, two), z3, t, V.free.none(Re.Link.zones(ls, at, two), 1, j, V.free.links(ls, at, two, 1, {==})), have.app(Re.Rec.zones(rs), z2, t, recs.free(rs, a, p, j, n, k, ej, ri, h3),
      have.app(Sa.Arrays(l), z1, t, V.free.none(Sa.Arrays(l), 1, j, free.arrays(l)), have.app(Sa.Spots(gone), Sa.Spots(own), t, Me2.free.spots(gone, a, 1n, p, j, ej, k, h2), Me2.free.spots(own, a, 1n, p, j, ej, k, h1)))))), keep, {==})

# One word
# --------

def swap(+a: Nat, +p: Nat, h: Gc.Alt(Gc.Le(1n+p, a), Gc.Le(1n+a, p))) -> Gc.Alt(Gc.Le(1n+a, p), Gc.Le(1n+p, a)):
  match h:
    case Inl{e}:
      Inr{e}
    case Inr{e}:
      Inl{e}

def Told.at(+nn: Lr.Nums, +ms: Lw.Marks(), +m2: Mem(), +w: Mm.Buffers, +a: Nat) -> Data:
  Se.Word.told(Nt.Wds.get(m2, a), nn, ms, w, a)

def dec.if(b: Bool, +rest: Re.Recs(), +p: Nat, +nn: Lr.Nums, +ms: Lw.Marks(), +m2: Mem(), +w: Mm.Buffers, +a: Nat, +e: {Nat.is_eq(p, a) == b : Bool}, t: Told.at(nn, ms, m2, w, p), h: Gc.Alt(Told.at(nn, ms, m2, w, a), Hp.Spots.apart(Re.Rec.spots(rest), a, 1n))) ->
  Gc.Alt(Told.at(nn, ms, m2, w, a), Hp.Spots.apart(Con{Gc.Spot{p, 1n}, Re.Rec.spots(rest)}, a, 1n)):
  match b e h:
    case True{} +e _:
      Inl{(%K.eq.nat(p, a, e) : Told.at(nn, ms, m2, w, _); t)}
    case False{} _ Inl{x}:
      Inl{x}
    case False{} +e Inr{x}:
      Inr{(swap(a, p, V.order(p, a, e)), x)}

# the owner said it, or the word is in no record that the turn wrote
def dec(rs: Re.Recs(), +nn: Lr.Nums, +ms: Lw.Marks(), +m2: Mem(), +w: Mm.Buffers, +a: Nat, t: Se.Spots.told(Re.Rec.spots(rs), nn, ms, m2, w)) -> Gc.Alt(Told.at(nn, ms, m2, w, a), Hp.Spots.apart(Re.Rec.spots(rs), a, 1n)):
  match rs t:
    case Nil{} _:
      Inr{Unit{}}
    case Con{Re.Rec{+id, +i, _}, +rest} Tuple{Tuple{x, _}, r}:
      +p = Nat.add(Words(i), id)
      dec.if(Nat.is_eq(p, a), rest, p, nn, ms, m2, w, a, {==}, x, dec(rest, nn, ms, m2, w, a, r))

def apart.join(xs: Spots(), +ys: Spots(), +a: Nat, +n: Nat, h: Hp.Spots.apart(xs, a, n), g: Hp.Spots.apart(ys, a, n)) -> Hp.Spots.apart(app(xs, ys), a, n):
  match xs h:
    case Nil{} _:
      g
    case Con{Gc.Spot{_, _}, rest} Tuple{x, r}:
      (x, apart.join(rest, ys, a, n, r, g))

# all that the lemma has for each word
def Known(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Spots(), +cs: S.Cells, +m2: Mem(), +u: Mm.Buffers, +w: Mm.Buffers, +n: U32) -> Data:
  Gc.And(Gc.And(Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w), S.Wrote(S.Cells.mem(cs), m2, app(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)), app(gone, Re.Rec.spots(rs))))),
    Gc.And(Gc.And({W.Size(w, 1) == Some{n} : Mu()}, Most(n)), Gc.And(Recs.in(rs, Words(n)), Se.Spots.told(Re.Rec.spots(rs), N.Prog.nums(g), N.Prog.marks(g), m2, w))))

def word.if(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Spots(), +cs: S.Cells, +m2: Mem(), +u: Mm.Buffers, +w: Mm.Buffers, +n: U32, +a: Nat, +keep: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w), +wr: S.Wrote(S.Cells.mem(cs), m2, app(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)), app(gone, Re.Rec.spots(rs)))),
  +sz: {W.Size(w, 1) == Some{n} : Mu()}, +mo: Most(n), +ri: Recs.in(rs, Words(n)), +e: Gc.Le(1n+a, Words(n)), +h1: Hp.Spots.apart(Re.Own.all(N.Cells.lanes(cs), l, N.Prog.layout(g)), a, 1n), +h2: Hp.Spots.apart(gone, a, 1n),
  t: Told.at(N.Prog.nums(g), N.Prog.marks(g), S.Cells.mem(cs), u, a), d: Gc.Alt(Told.at(N.Prog.nums(g), N.Prog.marks(g), m2, w, a), Hp.Spots.apart(Re.Rec.spots(rs), a, 1n))) -> Told.at(N.Prog.nums(g), N.Prog.marks(g), m2, w, a):
  match d:
    case Inl{x}:
      x
    case Inr{+h3}:
      +own = Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g))
      told.kept(Nt.Wds.get(S.Cells.mem(cs), a), Nt.Wds.get(m2, a), N.Prog.nums(g), N.Prog.marks(g), u, w, a, wrote.kept(S.Cells.mem(cs), m2, app(own, app(gone, Re.Rec.spots(rs))), a, apart.join(own, app(gone, Re.Rec.spots(rs)), a, 1n, Wh.spans(N.Cells.lanes(cs), l, N.Prog.layout(g), a, 1n, h1), apart.join(gone, Re.Rec.spots(rs), a, 1n, h2, h3)), wr),
        (%none.u(a) : Sp.Same(u, w, 1, _); half.same(g, l, rs, ls, gone, cs, u, w, n, a, 0n, keep, {==}, e, ri, h1, h2, h3)), (%one.u(a) : Sp.Same(u, w, 1, _); half.same(g, l, rs, ls, gone, cs, u, w, n, a, 1n, keep, {==}, e, ri, h1, h2, h3)),
        raw(N.Prog.nums(g), N.Prog.marks(g), w, n, a, sz, mo, e), t)

def word(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Spots(), +cs: S.Cells, +m2: Mem(), +u: Mm.Buffers, +w: Mm.Buffers, +n: U32, +a: Nat, k: Known(g, l, rs, ls, gone, cs, m2, u, w, n), +e: Gc.Le(1n+a, Words(n)),
  +h1: Hp.Spots.apart(Re.Own.all(N.Cells.lanes(cs), l, N.Prog.layout(g)), a, 1n), +h2: Hp.Spots.apart(gone, a, 1n), t: Told.at(N.Prog.nums(g), N.Prog.marks(g), S.Cells.mem(cs), u, a)) -> Told.at(N.Prog.nums(g), N.Prog.marks(g), m2, w, a):
  match k:
    case Tuple{Tuple{+keep, +wr}, Tuple{Tuple{+sz, +mo}, Tuple{+ri, tr}}}:
      word.if(g, l, rs, ls, gone, cs, m2, u, w, n, a, keep, wr, sz, mo, ri, e, h1, h2, t, dec(rs, N.Prog.nums(g), N.Prog.marks(g), m2, w, a, tr))

# Places
# ------

def next.sum(+p: Nat, +a: Nat) -> Gc.Le(Nat.add(p, 1n+a), Nat.add(1n+p, a)):
  %Equal.sym(Nat, Nat.add(p, 1n+a), 1n+Nat.add(p, a), K.add.succ(p, a)) : Gc.Le(_, Nat.add(1n+p, a))
  K.le.refl(1n+Nat.add(p, a))

def next.le(+a: Nat) -> Gc.Le(a, 1n+a):
  K.le.succ(a, a, K.le.refl(a))

def words(k: Nat, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Spots(), +cs: S.Cells, +m2: Mem(), +u: Mm.Buffers, +w: Mm.Buffers, +n: U32, +a: Nat, +kn: Known(g, l, rs, ls, gone, cs, m2, u, w, n), +e: Gc.Le(Nat.add(k, a), Words(n)),
  +h1: Hp.Spots.apart(Re.Own.all(N.Cells.lanes(cs), l, N.Prog.layout(g)), a, k), +h2: Hp.Spots.apart(gone, a, k), t: Se.Words.told(k, N.Prog.nums(g), N.Prog.marks(g), S.Cells.mem(cs), u, a)) -> Se.Words.told(k, N.Prog.nums(g), N.Prog.marks(g), m2, w, a):
  match k e h1 h2 t:
    case 0n _ _ _ _:
      Unit{}
    case 1n++p +e +h1 +h2 Tuple{x, r}:
      +own = Re.Own.all(N.Cells.lanes(cs), l, N.Prog.layout(g))
      +hi = Nat.add(1n+p, a)
      +o = {K.le.right(p, a) : Gc.Le(1n+a, hi)}
      (word(g, l, rs, ls, gone, cs, m2, u, w, n, a, kn, K.le.trans(1n+a, hi, Words(n), o, e), Ap.one.within(a, hi, 1n+p, a, 1n, own, K.le.refl(a), o, K.le.refl(hi), h1), Ap.one.within(a, hi, 1n+p, a, 1n, gone, K.le.refl(a), o, K.le.refl(hi), h2), x),
        words(p, g, l, rs, ls, gone, cs, m2, u, w, n, 1n+a, kn, K.le.trans(Nat.add(p, 1n+a), hi, Words(n), next.sum(p, a), e), Ap.one.within(a, hi, 1n+p, 1n+a, p, own, next.le(a), next.sum(p, a), K.le.refl(hi), h1),
          Ap.one.within(a, hi, 1n+p, 1n+a, p, gone, next.le(a), next.sum(p, a), K.le.refl(hi), h2), r))

def spots(ps: Spots(), +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Spots(), +cs: S.Cells, +m2: Mem(), +u: Mm.Buffers, +w: Mm.Buffers, +n: U32, +kn: Known(g, l, rs, ls, gone, cs, m2, u, w, n), i: Ap.Within(ps, 0n, Words(n)),
  h1: Ap.Apart(ps, Re.Own.all(N.Cells.lanes(cs), l, N.Prog.layout(g))), h2: Ap.Apart(ps, gone), t: Se.Spots.told(ps, N.Prog.nums(g), N.Prog.marks(g), S.Cells.mem(cs), u)) -> Se.Spots.told(ps, N.Prog.nums(g), N.Prog.marks(g), m2, w):
  match ps i h1 h2 t:
    case Nil{} _ _ _ _:
      Unit{}
    case Con{Gc.Spot{+a, +k}, +rest} Tuple{Tuple{_, e}, i} Tuple{x1, r1} Tuple{x2, r2} Tuple{t, ts}:
      (words(k, g, l, rs, ls, gone, cs, m2, u, w, n, a, kn, e, x1, x2, t), spots(rest, g, l, rs, ls, gone, cs, m2, u, w, n, kn, i, r1, r2, ts))

# Lists
# -----

def told.app(xs: Spots(), +ys: Spots(), +nn: Lr.Nums, +ms: Lw.Marks(), +m: Mem(), +w: Mm.Buffers, h: Se.Spots.told(xs, nn, ms, m, w), g: Se.Spots.told(ys, nn, ms, m, w)) -> Se.Spots.told(app(xs, ys), nn, ms, m, w):
  match xs h:
    case Nil{} _:
      g
    case Con{Gc.Spot{_, _}, rest} Tuple{a, r}:
      (a, told.app(rest, ys, nn, ms, m, w, r, g))

def told.left(xs: Spots(), +ys: Spots(), +nn: Lr.Nums, +ms: Lw.Marks(), +m: Mem(), +w: Mm.Buffers, h: Se.Spots.told(app(xs, ys), nn, ms, m, w)) -> Se.Spots.told(xs, nn, ms, m, w):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, _}, rest} Tuple{a, r}:
      (a, told.left(rest, ys, nn, ms, m, w, r))

def told.right(xs: Spots(), +ys: Spots(), +nn: Lr.Nums, +ms: Lw.Marks(), +m: Mem(), +w: Mm.Buffers, h: Se.Spots.told(app(xs, ys), nn, ms, m, w)) -> Se.Spots.told(ys, nn, ms, m, w):
  match xs h:
    case Nil{} h:
      h
    case Con{Gc.Spot{_, _}, rest} Tuple{_, r}:
      told.right(rest, ys, nn, ms, m, w, r)

def two.eq(-P: Nat -> Nat -> Data, +b: Nat, +a: Nat, +m: Nat, +n: Nat, e: {b == a : Nat}, f: {m == n : Nat}, x: P(b)(m)) -> P(a)(n):
  %e : P(_)(n)
  %f : P(b)(_)
  x

def has.told(ps: Spots(), +a: Nat, +n: Nat, +nn: Lr.Nums, +ms: Lw.Marks(), +m: Mem(), +w: Mm.Buffers, h: Se.Spots.told(ps, nn, ms, m, w), g: Gc.Spots.has(ps, a, n)) -> Se.Words.told(n, nn, ms, m, w, a):
  match ps h g:
    case Nil{} _ x:
      match x:
    case Con{Gc.Spot{+b, +k}, _} Tuple{x, _} Inl{Tuple{e, f}}:
      two.eq(+a => +n => Se.Words.told(n, nn, ms, m, w, a), b, a, k, n, e, f, x)
    case Con{Gc.Spot{_, _}, rest} Tuple{_, r} Inr{q}:
      has.told(rest, a, n, nn, ms, m, w, r, q)

def had.told(ps: Spots(), +qs: Spots(), +nn: Lr.Nums, +ms: Lw.Marks(), +m: Mem(), +w: Mm.Buffers, +h: Se.Spots.told(qs, nn, ms, m, w), g: Re.All.had(ps, qs)) -> Se.Spots.told(ps, nn, ms, m, w):
  match ps g:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{x, r}:
      (has.told(qs, a, n, nn, ms, m, w, h, x), had.told(rest, qs, nn, ms, m, w, h, r))

def has.apart(ps: Spots(), +a: Nat, +n: Nat, +ls: Spots(), h: Ap.Apart(ps, ls), g: Gc.Spots.has(ps, a, n)) -> Hp.Spots.apart(ls, a, n):
  match ps h g:
    case Nil{} _ x:
      match x:
    case Con{Gc.Spot{+b, +k}, _} Tuple{x, _} Inl{Tuple{e, f}}:
      two.eq(+a => +n => Hp.Spots.apart(ls, a, n), b, a, k, n, e, f, x)
    case Con{Gc.Spot{_, _}, rest} Tuple{_, r} Inr{q}:
      has.apart(rest, a, n, ls, r, q)

def had.apart(ps: Spots(), +qs: Spots(), +ls: Spots(), +h: Ap.Apart(qs, ls), g: Re.All.had(ps, qs)) -> Ap.Apart(ps, ls):
  match ps g:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{x, r}:
      (has.apart(qs, a, n, ls, h, x), had.apart(rest, qs, ls, h, r))

def Below(+hi: Nat, +a: Nat, +n: Nat) -> Data:
  Gc.And(Gc.Le(0n, a), Gc.Le(Nat.add(n, a), hi))

def has.within(ps: Spots(), +a: Nat, +n: Nat, +hi: Nat, h: Ap.Within(ps, 0n, hi), g: Gc.Spots.has(ps, a, n)) -> Below(hi, a, n):
  match ps h g:
    case Nil{} _ x:
      match x:
    case Con{Gc.Spot{+b, +k}, _} Tuple{x, _} Inl{Tuple{e, f}}:
      two.eq(+a => +n => Below(hi, a, n), b, a, k, n, e, f, x)
    case Con{Gc.Spot{_, _}, rest} Tuple{_, r} Inr{q}:
      has.within(rest, a, n, hi, r, q)

def had.within(ps: Spots(), +qs: Spots(), +hi: Nat, +h: Ap.Within(qs, 0n, hi), g: Re.All.had(ps, qs)) -> Ap.Within(ps, 0n, hi):
  match ps g:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{x, r}:
      (has.within(qs, a, n, hi, h, x), had.within(rest, qs, hi, h, r))

def within.left(xs: Spots(), +ys: Spots(), +lo: Nat, +hi: Nat, h: Ap.Within(app(xs, ys), lo, hi)) -> Ap.Within(xs, lo, hi):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, _}, rest} Tuple{a, r}:
      (a, within.left(rest, ys, lo, hi, r))

def snd.of(-A: Data, -B: Data, h: Gc.And(A, B)) -> B:
  match h:
    case Tuple{_, b}:
      b

def fst.of(-A: Data, -B: Data, h: Gc.And(A, B)) -> A:
  match h:
    case Tuple{a, _}:
      a

def right.if(b: Bool, +ps: Spots(), +xs: Spots(), +y: Rt.Layout, +one: S.Lane, +rest: List<&2, S.Lane>, h: Ap.Apart(ps, S.Spaces.spans([one], y)), g: Ap.Apart(ps, S.Spaces.spans(rest, y))) -> Ap.Apart(ps, S.Spaces.spans(Bool.pick(List<&2, S.Lane>, b, [one], rest), y)):
  match b:
    case True{}:
      h
    case False{}:
      g

def apart.nil(ps: Spots()) -> Ap.Apart(ps, Nil{}):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{_, _}, rest}:
      (Unit{}, apart.nil(rest))

def nil.app(xs: Spots()) -> {app(xs, Nil{}) == xs : Spots()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(Spots(), Spots(), k => Con{x, k}, app(rest, Nil{}), rest, nil.app(rest))

# apart from the spans of all lanes, so from those of one
def only.apart(ss: List<&2, S.Lane>, +ps: Spots(), +y: Rt.Layout, +l: Nat, +h: Ap.Apart(ps, S.Spaces.spans(ss, y))) -> Ap.Apart(ps, Re.Own.spans(ss, l, y)):
  match ss h:
    case Nil{} h:
      h
    case Con{S.Lane{+k, +s}, +rest} +h:
      +q = Ap.apart.right(ps, S.Space.spans(y, s), S.Spaces.spans(rest, y), h)
      right.if(Nat.is_eq(k, l), ps, Nil{}, y, S.Lane{k, s}, Re.Lanes.only(rest, l), (%Equal.sym(Spots(), app(S.Space.spans(y, s), Nil{}), S.Space.spans(y, s), nil.app(S.Space.spans(y, s))) : Ap.Apart(ps, _); fst.of(Ap.Apart(ps, S.Space.spans(y, s)), Ap.Apart(ps, S.Spaces.spans(rest, y)), q)),
        only.apart(rest, ps, y, l, snd.of(Ap.Apart(ps, S.Space.spans(y, s)), Ap.Apart(ps, S.Spaces.spans(rest, y)), q)))

def recs.in(rs: Re.Recs(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +hi: Nat, +i: Ap.Within(N.Cells.notes(cs), 0n, hi), h: Re.Recs.now(rs, cs, u, w)) -> Recs.in(rs, hi):
  match rs h:
    case Nil{} _:
      Unit{}
    case Con{Re.Rec{+id, +k, _}, rest} Tuple{Tuple{x, y}, Tuple{_, r}}:
      ((snd.of(Gc.Le(0n, id), Gc.Le(Nat.add(6n, id), hi), has.within(N.Cells.notes(cs), id, 6n, hi, i, x)), y), recs.in(rest, cs, u, w, hi, i, r))

# The law
# -------

# the bottom frame is in the memory, since a lane has its watched frames there
def low.in(ss: List<&2, S.Lane>, +y: Rt.Layout, +shown: Spots(), +notes: Spots(), +hi: Nat, la: S.Cells.last(y, shown, notes, ss), i: Ap.Within(S.Spaces.spans(ss, y), 0n, hi)) -> Gc.Le(4n, hi):
  match ss la i:
    case Nil{} x _:
      match x:
    case Con{S.Lane{_, S.Space{_, _, +base, _, _, _}}, _} _ Tuple{Tuple{_, +a}, _}:
      K.le.trans(4n, Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words())), hi, K.le.trans(4n, S.Watch.words(), Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words())), {==}, K.le.add(S.Watch.words(), Nat.sub(base, S.Watch.words()))), a)

def Low() -> Spots():
  [Gc.Spot{2n, 2n}]

def low.apart(+ls: Spots(), h: Hp.Spots.apart(ls, 0n, 4n)) -> Ap.Apart(Low(), ls):
  (Ap.one.within(0n, 4n, 4n, 2n, 2n, ls, {==}, {==}, {==}, h), Unit{})

# apart from the word 0 to 4, in the two forms
def four(ps: Spots(), h: Hp.Spots.apart(ps, 0n, 4n)) -> Ap.Apart([Gc.Spot{0n, 4n}], ps):
  (h, Unit{})

def Apart.all(+shown: Spots(), +notes: Spots(), +own: Spots()) -> Data:
  Gc.And(Gc.And(Ap.Apart(shown, own), Ap.Apart(notes, own)), Gc.And(Ap.Apart(shown, notes), Gc.And(Hp.Spots.apart(notes, 0n, 4n), Hp.Spots.apart(own, 2n, 2n))))

def apart.all(+y: Rt.Layout, +m: Mem(), +shown: Spots(), +notes: Spots(), +ss: List<&2, S.Lane>, +l: Nat, +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +he: Wh.Held(y, S.Cells{m, shown, notes, ss})) -> Apart.all(shown, notes, Re.Own.all(ss, l, y)):
  +all = S.Spaces.spans(ss, y)
  +own = Re.Own.spans(ss, l, y)
  +r = Ap.are.app(shown, app(notes, all), Ap.places.are(y, m, shown, notes, ss, fine))
  +a = Ap.apart.right(shown, notes, all, snd.of(S.Yes(S.Spots.are_apart(app(notes, all))), Ap.Apart(shown, app(notes, all)), r))
  +b = snd.of(S.Yes(S.Spots.are_apart(all)), Ap.Apart(notes, all), Ap.are.app(notes, all, fst.of(S.Yes(S.Spots.are_apart(app(notes, all))), Ap.Apart(shown, app(notes, all)), r)))
  +lo = Ap.places.low(y, m, shown, notes, ss, fine)
  +c = Ap.apart.app(notes, all, 0n, 4n, snd.of(Hp.Spots.apart(shown, 0n, 4n), Hp.Spots.apart(app(notes, all), 0n, 4n), Ap.apart.app(shown, app(notes, all), 0n, 4n, lo)))
  +d = only.apart(ss, [Gc.Spot{0n, 4n}], y, l, four(all, snd.of(Hp.Spots.apart(notes, 0n, 4n), Hp.Spots.apart(all, 0n, 4n), c)))
  ((Wh.joins(shown, ss, l, y, only.apart(ss, shown, y, l, snd.of(Ap.Apart(shown, notes), Ap.Apart(shown, all), a)), Wh.shown(y, S.Cells{m, shown, notes, ss}, l, he)), Wh.joins(notes, ss, l, y, only.apart(ss, notes, y, l, b), Wh.notes(y, S.Cells{m, shown, notes, ss}, l, he))), (fst.of(Ap.Apart(shown, notes), Ap.Apart(shown, all), a), (fst.of(Hp.Spots.apart(notes, 0n, 4n), Hp.Spots.apart(all, 0n, 4n), c), Wh.join(ss, l, y, 2n, 2n, Ap.one.within(0n, 4n, 4n, 2n, 2n, own, {==}, {==}, {==}, fst.of(Hp.Spots.apart(own, 0n, 4n), Unit, d)), Wh.low(y, S.Cells{m, shown, notes, ss}, l, 2n, 2n, {==}, he, Inr{{==}})))))

def told.parts(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Spots(), +m: Mem(), +shown: Spots(), +notes: Spots(), +ss: List<&2, S.Lane>, +m2: Mem(), +js: Spots(), +ns: Spots(), +ks: Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +n: U32,
  +kn: Known(g, l, rs, ls, gone, S.Cells{m, shown, notes, ss}, m2, u, w, n), +lo: Gc.Le(4n, Words(n)), +i1: Ap.Within(shown, 0n, Words(n)), +i2: Ap.Within(notes, 0n, Words(n)), a: Apart.all(shown, notes, Re.Own.all(ss, l, N.Prog.layout(g))), +had: Re.All.had(ks, notes), +hg: Re.All.had(gone, notes), +ag: Ap.Apart(gone, ks),
  +tj: Se.Spots.told(app(js, ns), N.Prog.nums(g), N.Prog.marks(g), m2, w), t: Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), u, S.Cells{m, shown, notes, ss})) -> Se.Spots.told(Con{Se.Bottom(), app(app(js, shown), app(ns, ks))}, N.Prog.nums(g), N.Prog.marks(g), m2, w):
  match a t:
    case Tuple{Tuple{+a1, +a2}, Tuple{+a3, Tuple{+a4, +a5}}} Tuple{+t0, +t1}:
      +nn = N.Prog.nums(g)
      +ms = N.Prog.marks(g)
      +own = Re.Own.all(ss, l, N.Prog.layout(g))
      +cs = {S.Cells{m, shown, notes, ss} : S.Cells}
      +g0 = fst.of(Hp.Spots.apart(gone, 0n, 4n), Unit, Ap.apart.sym(gone, [Gc.Spot{0n, 4n}], had.apart(gone, notes, [Gc.Spot{0n, 4n}], Ap.apart.sym([Gc.Spot{0n, 4n}], notes, four(notes, a4)), hg)))
      +gs = Ap.apart.sym(gone, shown, had.apart(gone, notes, shown, Ap.apart.sym(shown, notes, a3), hg))
      +b = spots(Low(), g, l, rs, ls, gone, cs, m2, u, w, n, kn, (({==}, lo), Unit{}), (a5, Unit{}), low.apart(gone, g0), (t0, Unit{}))
      +c = spots(shown, g, l, rs, ls, gone, cs, m2, u, w, n, kn, i1, a1, gs, told.left(shown, notes, nn, ms, m, u, t1))
      +d = spots(ks, g, l, rs, ls, gone, cs, m2, u, w, n, kn, had.within(ks, notes, Words(n), i2, had), had.apart(ks, notes, own, a2, had), Ap.apart.sym(gone, ks, ag), had.told(ks, notes, nn, ms, m, u, told.right(shown, notes, nn, ms, m, u, t1), had))
      (fst.of(Se.Words.told(2n, nn, ms, m2, w, 2n), Unit, b), told.app(app(js, shown), app(ns, ks), nn, ms, m2, w, told.app(js, shown, nn, ms, m2, w, told.left(js, ns, nn, ms, m2, w, tj), c), told.app(ns, ks, nn, ms, m2, w, told.right(js, ns, nn, ms, m2, w, tj), d)))

def told.size(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Spots(), +m: Mem(), +shown: Spots(), +notes: Spots(), +ss: List<&2, S.Lane>, +m2: Mem(), +js: Spots(), +ns: Spots(), +ks: Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +n: U32, +mo: Most(n),
  +keep: Sa.Keeps(Re.Zones(g, l, S.Cells{m, shown, notes, ss}, rs, ls, gone), u, w), +wr: S.Wrote(m, m2, app(Re.Own.spans(ss, l, N.Prog.layout(g)), app(gone, Re.Rec.spots(rs)))), +sz: {W.Size(w, 1) == Some{n} : Mu()}, +i: Ap.Within(app(shown, app(notes, S.Spaces.spans(ss, N.Prog.layout(g)))), 0n, Words(n)),
  +fine: S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}), +he: Wh.Held(N.Prog.layout(g), S.Cells{m, shown, notes, ss}), +rn: Re.Recs.now(rs, S.Cells{m, shown, notes, ss}, u, w), +had: Re.All.had(ks, notes), +hg: Re.All.had(gone, notes), +ag: Ap.Apart(gone, ks), +tf: Se.Spots.told(app(app(js, ns), Re.Rec.spots(rs)), N.Prog.nums(g), N.Prog.marks(g), m2, w),
  t: Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), u, S.Cells{m, shown, notes, ss})) -> Se.Spots.told(Con{Se.Bottom(), app(app(js, shown), app(ns, ks))}, N.Prog.nums(g), N.Prog.marks(g), m2, w):
  +y = N.Prog.layout(g)
  +nn = N.Prog.nums(g)
  +ms = N.Prog.marks(g)
  +all = S.Spaces.spans(ss, y)
  +i1 = within.left(shown, app(notes, all), 0n, Words(n), i)
  +i3 = R.within.split(shown, app(notes, all), 0n, Words(n), i)
  +i2 = within.left(notes, all, 0n, Words(n), i3)
  +kn = {((keep, wr), ((sz, mo), (recs.in(rs, S.Cells{m, shown, notes, ss}, u, w, Words(n), i2, rn), told.right(app(js, ns), Re.Rec.spots(rs), nn, ms, m2, w, tf)))) : Known(g, l, rs, ls, gone, S.Cells{m, shown, notes, ss}, m2, u, w, n)}
  told.parts(g, l, rs, ls, gone, m, shown, notes, ss, m2, js, ns, ks, u, w, n, kn, low.in(ss, y, shown, notes, Words(n), R.fine.last(y, m, shown, notes, ss, fine), R.within.split(notes, all, 0n, Words(n), i3)), i1, i2, apart.all(y, m, shown, notes, ss, l, fine, he), had, hg, ag,
    told.left(app(js, ns), Re.Rec.spots(rs), nn, ms, m2, w, tf), t)

def told.ex(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Spots(), +m: Mem(), +shown: Spots(), +notes: Spots(), +ss: List<&2, S.Lane>, +m2: Mem(), +js: Spots(), +ns: Spots(), +ks: Spots(), +u: Mm.Buffers, +w: Mm.Buffers, z: Re.Memory.fits(w), r: R.Real.at(N.Prog.layout(g), u, shown, notes, ss),
  +keep: Sa.Keeps(Re.Zones(g, l, S.Cells{m, shown, notes, ss}, rs, ls, gone), u, w), +wr: S.Wrote(m, m2, app(Re.Own.spans(ss, l, N.Prog.layout(g)), app(gone, Re.Rec.spots(rs)))),
  +fine: S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}), +he: Wh.Held(N.Prog.layout(g), S.Cells{m, shown, notes, ss}), +rn: Re.Recs.now(rs, S.Cells{m, shown, notes, ss}, u, w), +had: Re.All.had(ks, notes), +hg: Re.All.had(gone, notes), +ag: Ap.Apart(gone, ks), +tf: Se.Spots.told(app(app(js, ns), Re.Rec.spots(rs)), N.Prog.nums(g), N.Prog.marks(g), m2, w),
  t: Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), u, S.Cells{m, shown, notes, ss})) -> Se.Spots.told(Con{Se.Bottom(), app(app(js, shown), app(ns, ks))}, N.Prog.nums(g), N.Prog.marks(g), m2, w):
  match z r:
    case Tuple{+n, Tuple{+sz, +mo}} Tuple{+k, Tuple{+sk, +i}}:
      +e = K.some.inj(U32, k, n, K.trans3(Mu(), Some{k}, W.Size(u, 1), W.Size(w, 1), Some{n}, Equal.sym(Mu(), W.Size(u, 1), Some{k}, sk), Equal.sym(Mu(), W.Size(w, 1), W.Size(u, 1), R.size.keeps(Re.Zones(g, l, S.Cells{m, shown, notes, ss}, rs, ls, gone), u, w, 1, keep, {==})), sz))
      told.size(g, l, rs, ls, gone, m, shown, notes, ss, m2, js, ns, ks, u, w, n, mo, keep, wr, sz, (%e : Ap.Within(app(shown, app(notes, S.Spaces.spans(ss, N.Prog.layout(g)))), 0n, Words(_)); i), fine, he, rn, had, hg, ag, tf, t)

def told.cells(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Spots(), cs: S.Cells, cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, keep: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w), st: Re.Cells.step(N.Prog.layout(g), l, rs, gone, cs, cs2), rn: Re.Recs.now(rs, cs, u, w), +z: Re.Memory.fits(w),
  +js: Spots(), +ns: Spots(), +ks: Spots(), e: {Se.Cells.shown(cs2) == app(js, Se.Cells.shown(cs)) : Spots()}, e2: {N.Cells.notes(cs2) == app(ns, ks) : Spots()}, had: Re.All.had(ks, N.Cells.notes(cs)), r: N.Cells.real(N.Prog.layout(g), u, cs), tf: Se.Spots.told(app(app(js, ns), Re.Rec.spots(rs)), N.Prog.nums(g), N.Prog.marks(g), S.Cells.mem(cs2), w),
  t: Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), u, cs)) -> Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), w, cs2):
  match cs cs2 keep st rn e e2 had r tf t:
    case S.Cells{+m, +shown, +notes, +ss} S.Cells{+m2, +shown2, +notes2, +ss2} +keep Tuple{Tuple{+f1, _}, Tuple{_, Tuple{Tuple{_, Tuple{+hg, +ag}}, Tuple{_, +wr}}}} +rn +e +e2 +had +re +tf t:
      %Equal.sym(Spots(), shown2, app(js, shown), e) : Se.Spots.told(Con{Se.Bottom(), app(_, notes2)}, N.Prog.nums(g), N.Prog.marks(g), m2, w)
      %Equal.sym(Spots(), notes2, app(ns, ks), e2) : Se.Spots.told(Con{Se.Bottom(), app(app(js, shown), _)}, N.Prog.nums(g), N.Prog.marks(g), m2, w)
      told.ex(g, l, rs, ls, gone, m, shown, notes, ss, m2, js, ns, ks, u, w, z, snd.of(N.Places.real(app(shown, app(notes, S.Spaces.spans(ss, N.Prog.layout(g))))), R.Real.at(N.Prog.layout(g), u, shown, notes, ss), re), keep, wr, f1, Wh.held(N.Prog.layout(g), S.Cells{m, shown, notes, ss}, u, f1, re), rn, had, hg, snd.of(Ap.Apart(gone, ns), Ap.Apart(gone, ks), Ap.apart.right(gone, ns, ks, (%e2 : Ap.Apart(gone, _); ag))), tf, t)

def told.step(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +js: Spots(), +ns: Spots(), +ks: Spots(), e: {Se.Cells.shown(cs2) == app(js, Se.Cells.shown(cs)) : Spots()}, e2: {N.Cells.notes(cs2) == app(ns, ks) : Spots()},
  h: Re.All.had(ks, N.Cells.notes(cs)), r: N.Cells.real(N.Prog.layout(g), u, cs), tf: Se.Spots.told(Ce.Fresh(rs, app(js, ns)), N.Prog.nums(g), N.Prog.marks(g), S.Cells.mem(cs2), w), t: Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), u, cs)) -> Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), w, cs2):
  match st:
    case Tuple{_, Tuple{k, Tuple{c, Tuple{Tuple{_, rn}, Tuple{_, Tuple{_, z}}}}}}:
      told.cells(g, l, rs, ls, gone, cs, cs2, u, w, k, c, rn, z, js, ns, ks, e, e2, h, r, tf, t)

# LAW
def told() -> Ce.Told.law():
  +g => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => +js => +ns => +ks => e => e2 => had => r => tf => t => told.step(g, l, rs, ls, gone, cs, cs2, u, w, st, js, ns, ks, e, e2, had, r, tf, t)
