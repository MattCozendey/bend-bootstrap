# lanes: the same writes on the call and on what is saved
# =======================================================
#
# The state speaks of the buffers in which the lane came to its call, and of those that it saved then. LAW sees: after the same writes the lane sees the same in both.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/group.bend as Sl
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_next_call.bend as Nc

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

# One write
# ---------

def step.is(+u: Mm.Buffers, +w: Mm.Buffers, +b: U32, +i: U32, +x: U32, +u2: Mm.Buffers, +w2: Mm.Buffers, e: Sc.Buffer.same(u, w, b), a: W.Changed(u, b, i, x, u2), c: W.Changed(w, b, i, x, w2)) -> Sc.Buffer.same(u2, w2, b):
  match a c:
    case Tuple{+d, Tuple{+e1, Tuple{_, +f1}}} Tuple{+q, Tuple{+e2, Tuple{_, +f2}}}:
      +dc = K.some.inj(Mm.Buffer, d, q, Equal.trans(Mb(), Some{d}, Mm.Buffers.at(u, b), Some{q}, Equal.sym(Mb(), Mm.Buffers.at(u, b), Some{d}, e1), Equal.trans(Mb(), Mm.Buffers.at(u, b), Mm.Buffers.at(w, b), Some{q}, e, e2)))
      %f1 : Sc.Buffer.same(_, w2, b)
      %f2 : Sc.Buffer.same(W.Written(u, b, i, x, d), _, b)
      %dc : Sc.Buffer.same(W.Written(u, b, i, x, d), W.Written(w, b, i, x, _), b)
      Equal.trans(Mb(), Mm.Buffers.at(W.Written(u, b, i, x, d), b), Some{Mm.Buffer.with_word(d, i, Me.Word.of(x))}, Mm.Buffers.at(W.Written(w, b, i, x, d), b), W.with.same(u, b, Mm.Buffer.with_word(d, i, Me.Word.of(x))),
        Equal.sym(Mb(), Mm.Buffers.at(W.Written(w, b, i, x, d), b), Some{Mm.Buffer.with_word(d, i, Me.Word.of(x))}, W.with.same(w, b, Mm.Buffer.with_word(d, i, Me.Word.of(x)))))

def step(q: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +b: U32, +i: U32, +x: U32, +c: U32, +q0: {U32.is_eq(c, b) == q : Bool}, +e: Sc.Buffer.same(u, w, c), +hu: W.In(u, b, i), +hw: W.In(w, b, i)) -> Sc.Buffer.same(St.Do(u, b, i, x), St.Do(w, b, i, x), c):
  match q:
    case True{}:
      +cb = Q.eq.of(c, b, q0)
      %Equal.sym(U32, c, b, cb) : Sc.Buffer.same(St.Do(u, b, i, x), St.Do(w, b, i, x), _)
      step.is(u, w, b, i, x, St.Do(u, b, i, x), St.Do(w, b, i, x), (%cb : Sc.Buffer.same(u, w, _); e), W.changed(u, b, i, x, St.Do(u, b, i, x), St.do.is(u, b, i, x, hu)), W.changed(w, b, i, x, St.Do(w, b, i, x), St.do.is(w, b, i, x, hw)))
    case False{}:
      Equal.trans(Mb(), Mm.Buffers.at(St.Do(u, b, i, x), c), Mm.Buffers.at(u, c), Mm.Buffers.at(St.Do(w, b, i, x), c), Sc.buffer.keep(u, b, i, x, St.Do(u, b, i, x), c, q0, St.do.is(u, b, i, x, hu)),
        Equal.trans(Mb(), Mm.Buffers.at(u, c), Mm.Buffers.at(w, c), Mm.Buffers.at(St.Do(w, b, i, x), c), e, Equal.sym(Mb(), Mm.Buffers.at(St.Do(w, b, i, x), c), Mm.Buffers.at(w, c), Sc.buffer.keep(w, b, i, x, St.Do(w, b, i, x), c, q0, St.do.is(w, b, i, x, hw)))))

# A list of writes
# ----------------

def buffer(cs: St.Stores(), +u: Mm.Buffers, +w: Mm.Buffers, +c: U32, +e: Sc.Buffer.same(u, w, c), hu: St.There(cs, u), hw: St.There(cs, w)) -> Sc.Buffer.same(St.After(cs, u), St.After(cs, w), c):
  match cs hu hw:
    case Nil{} _ _:
      e
    case Con{St.Store{+b, +i, +x}, +rest} Tuple{+pu, +mu} Tuple{+pw, +mw}:
      step(U32.is_eq(c, b), St.After(rest, u), St.After(rest, w), b, i, x, c, {==}, buffer(rest, u, w, c, e, mu, mw), St.after.in(rest, u, b, i, mu, pu), St.after.in(rest, w, b, i, mw, pw))

def get(cs: St.Stores(), +u: Mm.Buffers, +w: Mm.Buffers, +b: U32, +i: U32, +e: {Me.Read(u, b, i) == Me.Read(w, b, i) : Maybe<&2, U32>}) -> {St.Get(cs, u, b, i) == St.Get(cs, w, b, i) : Maybe<&2, U32>}:
  match cs:
    case Nil{}:
      e
    case Con{St.Store{+c, +j, +x}, +rest}:
      Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, m => Bool.pick(Maybe<&2, U32>, St.Same(c, j, b, i), Some{x}, m), St.Get(rest, u, b, i), St.Get(rest, w, b, i), get(rest, u, w, b, i, e))

def read(+cs: St.Stores(), +u: Mm.Buffers, +w: Mm.Buffers, +b: U32, +i: U32, +hu: St.There(cs, u), +hw: St.There(cs, w), +e: {Me.Read(u, b, i) == Me.Read(w, b, i) : Maybe<&2, U32>}) -> {Me.Read(St.After(cs, u), b, i) == Me.Read(St.After(cs, w), b, i) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(St.After(cs, u), b, i), St.Get(cs, u, b, i), Me.Read(St.After(cs, w), b, i), St.get(cs, u, b, i, hu),
    Equal.trans(Maybe<&2, U32>, St.Get(cs, u, b, i), St.Get(cs, w, b, i), Me.Read(St.After(cs, w), b, i), get(cs, u, w, b, i, e), Equal.sym(Maybe<&2, U32>, Me.Read(St.After(cs, w), b, i), St.Get(cs, w, b, i), St.get(cs, w, b, i, hw))))

def words(n: Nat, +cs: St.Stores(), +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +hu: St.There(cs, u), +hw: St.There(cs, w), h: S.Words.both(n, u, 0, i, w, 0, i)) -> S.Words.both(n, St.After(cs, u), 0, i, St.After(cs, w), 0, i):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{a, rest}:
      (read(cs, u, w, 0, Gr.U(Nat.add(i, p)), hu, hw, a), words(p, cs, u, w, i, hu, hw, rest))

def arrays(l: Nat, +cs: St.Stores(), +u: Mm.Buffers, +w: Mm.Buffers, e: Nc.Arrays.same(l, u, w), +hu: St.There(cs, u), +hw: St.There(cs, w)) -> Nc.Arrays.same(l, St.After(cs, u), St.After(cs, w)):
  match l e:
    case 0n +e:
      buffer(cs, u, w, 2, e, hu, hw)
    case 1n+_ _:
      Unit{}

# LAW
def sees(+l: Nat, +two: Nat, +cs: St.Stores(), +u: Mm.Buffers, +w: Mm.Buffers, +hu: St.There(cs, u), +hw: St.There(cs, w), h: Nc.Seen(l, two, u, w)) -> Nc.Seen(l, two, St.After(cs, u), St.After(cs, w)):
  match h:
    case ((e1, (e2, e3)), (a, (b, +z))):
      ((buffer(cs, u, w, 1, e1, hu, hw), (arrays(l, cs, u, w, e2, hu, hw), buffer(cs, u, w, 3, e3, hu, hw))), (words(Nat.sub(Sl.Slice.links(two), 16n), cs, u, w, 16n, hu, hw, a), (words(4n, cs, u, w, Nat.add(Sl.Slice.links(two), 96n), hu, hw, b), read(cs, w, u, 0, 0, hw, hu, z))))

def same.trans(+u: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +b: U32, a: Sc.Buffer.same(u, v, b), c: Sc.Buffer.same(v, w, b)) -> Sc.Buffer.same(u, w, b):
  Equal.trans(Mb(), Mm.Buffers.at(u, b), Mm.Buffers.at(v, b), Mm.Buffers.at(w, b), a, c)

def arrays.trans(l: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, a: Nc.Arrays.same(l, u, v), c: Nc.Arrays.same(l, v, w)) -> Nc.Arrays.same(l, u, w):
  match l a c:
    case 0n a c:
      same.trans(u, v, w, 2, a, c)
    case 1n+_ _ _:
      Unit{}

def trans(+l: Nat, +two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, h: Nc.Seen(l, two, u, v), g: Nc.Seen(l, two, v, w)) -> Nc.Seen(l, two, u, w):
  match h g:
    case Tuple{Tuple{e1, Tuple{e2, e3}}, Tuple{a, Tuple{b, y}}} Tuple{Tuple{f1, Tuple{f2, f3}}, Tuple{c, Tuple{d, z}}}:
      ((same.trans(u, v, w, 1, e1, f1), (arrays.trans(l, u, v, w, e2, f2), same.trans(u, v, w, 3, e3, f3))), (Se.words.trans(Nat.sub(Sl.Slice.links(two), 16n), u, v, w, 0, 16n, a, c), (Se.words.trans(4n, u, v, w, 0, Nat.add(Sl.Slice.links(two), 96n), b, d), Equal.trans(Maybe<&2, U32>, Me.Read(w, 0, 0), Me.Read(v, 0, 0), Me.Read(u, 0, 0), z, y))))
