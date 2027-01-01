# Where Enter writes in control
# =============================
#
# a: the first word of the links of the slice; f: the word of 64 bits where the frame of the depth 1 starts. The four locals are before the links, and behind the registers.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../shared/word.bend as Wt
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lanes.bend as La
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/exp.bend as Ex
import ../../Code/impl.bend as Cd
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_enter.bend as E
import ./lanes_enter_run.bend as Er
import ./lanes_enter_control.bend as Cc

# The numbers
# -----------

def Fp(+top: Nat) -> Nat:
  Fr.Fp(1n, top, False{})

def fp.is(+top: Nat) -> {Fp(top) == Nat.add(64n, Nat.double(top)) : Nat}:
  Li.lineq([Nat.double(top)], Li.Ex.add{Li.Ex.k{64n}, Li.Ex.mul{1n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{64n}, Li.Ex.v{0n}}, {==})

def le.of(+a: Nat, +b: Nat, e: {a == b : Nat}) -> Gc.Le(a, b):
  %e : Gc.Le(a, _)
  K.le.refl(a)

def links.low(+d: Nat) -> Gc.Le(Nat.add(256n, Q.times2(5n, d)), Nat.add(128n, Sl.Slice.links(d))):
  le.of(Nat.add(256n, Q.times2(5n, d)), Nat.add(128n, Sl.Slice.links(d)), Sl.size.nat(d))

# LEMMA: the four locals are before the links
def wide(+top: Nat, +ht: Gc.Le(2n, top)) -> Gc.Le(Nat.add(4n, Nat.double(Fp(top))), Sl.Slice.links(Nat.double(top))):
  +d = Nat.double(top)
  %Equal.sym(Nat, Fp(top), Nat.add(64n, d), fp.is(top)) : Gc.Le(Nat.add(4n, Nat.double(_)), Sl.Slice.links(d))
  Li.le([top, Sl.Slice.links(d)], [Li.Two{Li.E.a{Li.E.k{256n}, Li.E.d{Li.E.d{Li.E.d{Li.E.d{Li.E.d{Li.E.d{Li.E.v{0n}}}}}}}}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}}, Li.Two{Li.E.k{2n}, Li.E.v{0n}}, Li.Two{Li.E.k{2n}, Li.E.v{0n}}],
    Li.E.a{Li.E.k{4n}, Li.E.d{Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.v{0n}}}}}, Li.E.v{1n}, (links.low(d), (ht, (ht, Unit{}))), {==})

def behind(+top: Nat) -> Gc.Le(64n, Nat.double(Fp(top))):
  %Equal.sym(Nat, Fp(top), Nat.add(64n, Nat.double(top)), fp.is(top)) : Gc.Le(64n, Nat.double(_))
  Li.le([top], [], Li.E.k{64n}, Li.E.d{Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.v{0n}}}}, Unit{}, {==})

# The places as numbers
# ---------------------

def link(+a: Nat, +j: Nat) -> {U32.add(Gr.U(a), Gr.U(j)) == Gr.U(Nat.add(a, j)) : U32}:
  Equal.sym(U32, Gr.U(Nat.add(a, j)), U32.add(Gr.U(a), Gr.U(j)), Gr.nat(a, j))

def local(+f: Nat, +j: Nat) -> {U32.add(Ls.At(f), Gr.U(j)) == Gr.U(Nat.add(Nat.double(f), j)) : U32}:
  %Equal.sym(U32, Ls.At(f), Gr.U(Nat.double(f)), Ls.at.u(f)) : {U32.add(_, Gr.U(j)) == Gr.U(Nat.add(Nat.double(f), j)) : U32}
  link(Nat.double(f), j)

# the slice holds the locals of f before its links a
def Fine(+a: Nat, +f: Nat) -> Data:
  Gc.And(Gc.Le(Nat.add(4n, Nat.double(f)), a), Gc.And(Gc.Le(64n, Nat.double(f)), {N.fits(Nu.n30(), Nat.add(128n, a)) == True{} : Bool}))

def link.end(+a: Nat, +j: Nat, +hj: Gc.Le(1n+j, 128n)) -> Gc.Le(1n+Nat.add(a, j), Nat.add(128n, a)):
  Li.le([a, j], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{128n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{128n}, Li.E.v{0n}}, (hj, Unit{}), {==})

def local.end(+a: Nat, +f: Nat, +j: Nat, +hj: Gc.Le(1n+j, 4n), +le: Gc.Le(Nat.add(4n, Nat.double(f)), a)) -> Gc.Le(1n+Nat.add(Nat.double(f), j), a):
  Li.le([a, f, j], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.k{4n}}, Li.Two{Li.E.a{Li.E.k{4n}, Li.E.d{Li.E.v{1n}}}, Li.E.v{0n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.v{2n}}}, Li.E.v{0n}, (hj, (le, Unit{})), {==})

def link.fits(+a: Nat, +j: Nat, +hj: Gc.Le(1n+j, 128n), f30: {N.fits(Nu.n30(), Nat.add(128n, a)) == True{} : Bool}) -> Cc.Fits(Nat.add(a, j)):
  Cc.fits.in(a, Nat.add(a, j), link.end(a, j, hj), f30)

# before the end of the slice
def local.slice(+a: Nat, +f: Nat, +j: Nat, +hj: Gc.Le(1n+j, 4n), +le: Gc.Le(Nat.add(4n, Nat.double(f)), a)) -> Gc.Le(1n+Nat.add(Nat.double(f), j), Nat.add(128n, a)):
  K.le.trans(1n+Nat.add(Nat.double(f), j), a, Nat.add(128n, a), local.end(a, f, j, hj, le), K.le.right(128n, a))

def link.place(+a: Nat, +j: Nat, +hj: Gc.Le(1n+j, 128n), +le: Gc.Le(64n, a), +f30: {N.fits(Nu.n30(), Nat.add(128n, a)) == True{} : Bool}) -> Cc.Place(U32.add(Gr.U(a), Gr.U(j)), 0n, 64n):
  (Nat.add(a, j), (link(a, j), (link.fits(a, j, hj, f30), Inl{K.le.trans(64n, a, Nat.add(a, j), le, K.le.add(a, j))})))

def local.low(+a: Nat, +f: Nat, +j: Nat, +hj: Gc.Le(1n+j, 4n), +h: Fine(a, f)) -> Cc.Place(U32.add(Ls.At(f), Gr.U(j)), 0n, 64n):
  (+le, (+lf, +f30)) = h
  (Nat.add(Nat.double(f), j), (local(f, j), (Cc.fits.in(a, Nat.add(Nat.double(f), j), local.slice(a, f, j, hj, le), f30), Inl{K.le.trans(64n, Nat.double(f), Nat.add(Nat.double(f), j), lf, K.le.add(Nat.double(f), j))})))

def local.link(+a: Nat, +f: Nat, +j: Nat, +hj: Gc.Le(1n+j, 4n), +h: Fine(a, f)) -> Cc.Place(U32.add(Ls.At(f), Gr.U(j)), a, Nat.add(128n, a)):
  (+le, (_, +f30)) = h
  (Nat.add(Nat.double(f), j), (local(f, j), (Cc.fits.in(a, Nat.add(Nat.double(f), j), local.slice(a, f, j, hj, le), f30), Inr{local.end(a, f, j, hj, le)})))

# the first one is the place t itself
def start(-P: U32 -> Data, +t: U32, h: P(U32.add(t, 0))) -> P(t):
  %Gr.zero(t) : P(_)
  h

def links64(+a: Nat, +f: Nat, h: Fine(a, f)) -> Gc.Le(64n, a):
  (+le, (+lf, _)) = h
  Li.le([a, f], [Li.Two{Li.E.a{Li.E.k{4n}, Li.E.d{Li.E.v{1n}}}, Li.E.v{0n}}, Li.Two{Li.E.k{64n}, Li.E.d{Li.E.v{1n}}}], Li.E.k{64n}, Li.E.v{0n}, (le, (lf, Unit{})), {==})

def fits30(+a: Nat, +f: Nat, h: Fine(a, f)) -> {N.fits(Nu.n30(), Nat.add(128n, a)) == True{} : Bool}:
  (_, (_, f30)) = h
  f30

# LEMMAS: the writes are outside of the registers, and the locals outside of the links
def out.links(+a: Nat, +f: Nat, +b: U32, +h: Fine(a, f)) -> Cc.Out(Er.Cs.a(Gr.U(a), b), 0n, 64n):
  +le = links64(a, f, h)
  +f30 = fits30(a, f, h)
  (({==}, link.place(a, 65n, {==}, le, f30)), (({==}, link.place(a, 64n, {==}, le, f30)), (({==}, link.place(a, 17n, {==}, le, f30)), Unit{})))

def out.locals(+a: Nat, +f: Nat, +l: U32, +h: U32, +fi: Fine(a, f)) -> Cc.Out(Er.Cs.c(Ls.At(f), l, h), 0n, 64n):
  (({==}, local.low(a, f, 3n, {==}, fi)), (({==}, local.low(a, f, 2n, {==}, fi)), (({==}, local.low(a, f, 1n, {==}, fi)), (({==}, start(x => Cc.Place(x, 0n, 64n), Ls.At(f), local.low(a, f, 0n, {==}, fi))), Unit{}))))

def out.far(+a: Nat, +f: Nat, +l: U32, +h: U32, +fi: Fine(a, f)) -> Cc.Out(Er.Cs.c(Ls.At(f), l, h), a, Nat.add(128n, a)):
  (({==}, local.link(a, f, 3n, {==}, fi)), (({==}, local.link(a, f, 2n, {==}, fi)), (({==}, local.link(a, f, 1n, {==}, fi)), (({==}, start(x => Cc.Place(x, a, Nat.add(128n, a)), Ls.At(f), local.link(a, f, 0n, {==}, fi))), Unit{}))))

# LEMMA: a link stays when the locals are written
def link.stays(+cs: St.Stores(), +v: Mm.Buffers, +a: Nat, +j: Nat, +hj: Gc.Le(1n+j, 128n), +x: U32, +f30: {N.fits(Nu.n30(), Nat.add(128n, a)) == True{} : Bool}, o: Cc.Out(cs, a, Nat.add(128n, a)), t: St.There(cs, v), h: {Me.Read(v, 0, U32.add(Gr.U(a), Gr.U(j))) == Some{x} : Maybe<&2, U32>}) ->
  {Me.Read(St.After(cs, v), 0, U32.add(Gr.U(a), Gr.U(j))) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(St.After(cs, v), 0, U32.add(Gr.U(a), Gr.U(j))), Me.Read(v, 0, U32.add(Gr.U(a), Gr.U(j))), Some{x},
    (%Equal.sym(U32, U32.add(Gr.U(a), Gr.U(j)), Gr.U(Nat.add(a, j)), link(a, j)) : {Me.Read(St.After(cs, v), 0, _) == Me.Read(v, 0, _) : Maybe<&2, U32>};
      Cc.read(cs, v, a, Nat.add(128n, a), Nat.add(a, j), link.fits(a, j, hj, f30), K.le.add(a, j), link.end(a, j, hj), o, t)), h)

# They can be written
# -------------------

def link.in(+v: Mm.Buffers, +a: Nat, +j: Nat, +hj: Gc.Le(1n+j, 128n), h: Cc.Size(v, a)) -> W.In(v, 0, U32.add(Gr.U(a), Gr.U(j))):
  %Equal.sym(U32, U32.add(Gr.U(a), Gr.U(j)), Gr.U(Nat.add(a, j)), link(a, j)) : W.In(v, 0, _)
  Cc.in.slice(v, a, Nat.add(a, j), link.end(a, j, hj), h)

def local.in(+v: Mm.Buffers, +a: Nat, +f: Nat, +j: Nat, +hj: Gc.Le(1n+j, 4n), le: Gc.Le(Nat.add(4n, Nat.double(f)), a), h: Cc.Size(v, a)) -> W.In(v, 0, U32.add(Ls.At(f), Gr.U(j))):
  %Equal.sym(U32, U32.add(Ls.At(f), Gr.U(j)), Gr.U(Nat.add(Nat.double(f), j)), local(f, j)) : W.In(v, 0, _)
  Cc.in.slice(v, a, Nat.add(Nat.double(f), j), local.slice(a, f, j, hj, le), h)

# What is there after the writes
# ------------------------------

def same(+b: U32, +i: U32) -> {St.Same(b, i, b, i) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(b, b), True{}, Q.eq.same(b)) : {Bool.and(_, U32.is_eq(i, i)) == True{} : Bool}
  Q.eq.same(i)

def here(+cs: St.Stores(), +v: Mm.Buffers, +i: U32, +x: U32) -> {St.Get(Con{St.Store{0, i, x}, cs}, v, 0, i) == Some{x} : Maybe<&2, U32>}:
  %Equal.sym(Bool, St.Same(0, i, 0, i), True{}, same(0, i)) : {Bool.pick(Maybe<&2, U32>, _, Some{x}, St.Get(cs, v, 0, i)) == Some{x} : Maybe<&2, U32>}
  {==}

def over(+cs: St.Stores(), +v: Mm.Buffers, +i: U32, +j: U32, +y: U32, +x: U32, ne: {U32.is_eq(j, i) == False{} : Bool}, h: {St.Get(cs, v, 0, i) == Some{x} : Maybe<&2, U32>}) -> {St.Get(Con{St.Store{0, j, y}, cs}, v, 0, i) == Some{x} : Maybe<&2, U32>}:
  %Equal.sym(Bool, U32.is_eq(j, i), False{}, ne) : {Bool.pick(Maybe<&2, U32>, Bool.and(U32.is_eq(0, 0), _), Some{y}, St.Get(cs, v, 0, i)) == Some{x} : Maybe<&2, U32>}
  h

def Has(+cs: St.Stores(), +v: Mm.Buffers, +i: U32, +x: U32) -> Data:
  {Me.Read(St.After(cs, v), 0, i) == Some{x} : Maybe<&2, U32>}

def got(+cs: St.Stores(), +v: Mm.Buffers, +i: U32, +x: U32, t: St.There(cs, v), h: {St.Get(cs, v, 0, i) == Some{x} : Maybe<&2, U32>}) -> Has(cs, v, i, x):
  Equal.trans(Maybe<&2, U32>, Me.Read(St.After(cs, v), 0, i), St.Get(cs, v, 0, i), Some{x}, St.get(cs, v, 0, i, t), h)

# LEMMA: the links after the first part
def links(+rl: U32, +b: U32, +v: Mm.Buffers, +t: St.There(Er.Cs.a(rl, b), v), +own: {Me.Read(v, 0, U32.add(rl, G.At.own())) == Some{b} : Maybe<&2, U32>}) ->
  Gc.And(Has(Er.Cs.a(rl, b), v, U32.add(rl, 17), 1), Gc.And(Has(Er.Cs.a(rl, b), v, U32.add(rl, 64), b), Gc.And(Has(Er.Cs.a(rl, b), v, U32.add(rl, 65), 3), Has(Er.Cs.a(rl, b), v, U32.add(rl, G.At.own()), b)))):
  +cs = {Er.Cs.a(rl, b) : St.Stores()}
  +c1 = {[St.Store{0, U32.add(rl, 17), 1}] : St.Stores()}
  +c2 = {Con{St.Store{0, U32.add(rl, 64), b}, c1} : St.Stores()}
  (got(cs, v, U32.add(rl, 17), 1, t, over(c2, v, U32.add(rl, 17), U32.add(rl, 65), 3, 1, T.far(rl, 65, 17, {==}), over(c1, v, U32.add(rl, 17), U32.add(rl, 64), b, 1, T.far(rl, 64, 17, {==}), here(Nil{}, v, U32.add(rl, 17), 1)))),
    (got(cs, v, U32.add(rl, 64), b, t, over(c2, v, U32.add(rl, 64), U32.add(rl, 65), 3, b, T.far(rl, 65, 64, {==}), here(c1, v, U32.add(rl, 64), b))),
      (got(cs, v, U32.add(rl, 65), 3, t, here(c2, v, U32.add(rl, 65), 3)),
        got(cs, v, U32.add(rl, G.At.own()), b, t, over(c2, v, U32.add(rl, G.At.own()), U32.add(rl, 65), 3, b, T.far(rl, 65, G.At.own(), {==}), over(c1, v, U32.add(rl, G.At.own()), U32.add(rl, 64), b, b, T.far(rl, 64, G.At.own(), {==}),
          over(Nil{}, v, U32.add(rl, G.At.own()), U32.add(rl, 17), 1, b, T.far(rl, 17, G.At.own(), {==}), own)))))))

def far0(+t: U32, +i: U32, h: {U32.is_eq(i, 0) == False{} : Bool}) -> {U32.is_eq(U32.add(t, i), t) == False{} : Bool}:
  %Gr.zero(t) : {U32.is_eq(U32.add(t, i), _) == False{} : Bool}
  T.far(t, i, 0, h)

# LEMMA: the locals after the last part
def locals(+t: U32, +l: U32, +h: U32, +v: Mm.Buffers, +g: St.There(Er.Cs.c(t, l, h), v)) ->
  Gc.And(Has(Er.Cs.c(t, l, h), v, t, 0), Gc.And(Has(Er.Cs.c(t, l, h), v, U32.add(t, 1), Wt.High(Wt.Kind.opq(), 0)), Gc.And(Has(Er.Cs.c(t, l, h), v, U32.add(t, 2), l), Has(Er.Cs.c(t, l, h), v, U32.add(t, 3), h)))):
  +cs = {Er.Cs.c(t, l, h) : St.Stores()}
  +o = Wt.High(Wt.Kind.opq(), 0)
  +c1 = {[St.Store{0, t, 0}] : St.Stores()}
  +c2 = {Con{St.Store{0, U32.add(t, 1), o}, c1} : St.Stores()}
  +c3 = {Con{St.Store{0, U32.add(t, 2), l}, c2} : St.Stores()}
  (got(cs, v, t, 0, g, over(c3, v, t, U32.add(t, 3), h, 0, far0(t, 3, {==}), over(c2, v, t, U32.add(t, 2), l, 0, far0(t, 2, {==}), over(c1, v, t, U32.add(t, 1), o, 0, far0(t, 1, {==}), here(Nil{}, v, t, 0))))),
    (got(cs, v, U32.add(t, 1), o, g, over(c3, v, U32.add(t, 1), U32.add(t, 3), h, o, T.far(t, 3, 1, {==}), over(c2, v, U32.add(t, 1), U32.add(t, 2), l, o, T.far(t, 2, 1, {==}), here(c1, v, U32.add(t, 1), o)))),
      (got(cs, v, U32.add(t, 2), l, g, over(c3, v, U32.add(t, 2), U32.add(t, 3), h, l, T.far(t, 3, 2, {==}), here(c2, v, U32.add(t, 2), l))),
        got(cs, v, U32.add(t, 3), h, g, here(c3, v, U32.add(t, 3), h)))))

def Locals(+t: U32, +l: U32, +h: U32, +v: Mm.Buffers) -> Data:
  Gc.And(Has(Er.Cs.c(t, l, h), v, t, 0), Gc.And(Has(Er.Cs.c(t, l, h), v, U32.add(t, 1), Wt.High(Wt.Kind.opq(), 0)), Gc.And(Has(Er.Cs.c(t, l, h), v, U32.add(t, 2), l), Has(Er.Cs.c(t, l, h), v, U32.add(t, 3), h))))

def second(+f: Nat) -> {Ls.At(1n+f) == U32.add(Ls.At(f), 2) : U32}:
  %Equal.sym(U32, Ls.At(1n+f), Gr.U(Nat.double(1n+f)), Ls.at.u(1n+f)) : {_ == U32.add(Ls.At(f), 2) : U32}
  %Equal.sym(U32, Ls.At(f), Gr.U(Nat.double(f)), Ls.at.u(f)) : {Gr.U(Nat.double(1n+f)) == U32.add(_, 2) : U32}
  Gr.eq([f], [], Gr.G.n{Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}}, Gr.G.a{Gr.G.n{Li.E.d{Li.E.v{0n}}}, Gr.G.k{2}}, {==})

def third(+f: Nat) -> {U32.add(Ls.At(1n+f), 1) == U32.add(Ls.At(f), 3) : U32}:
  %Equal.sym(U32, Ls.At(1n+f), Gr.U(Nat.double(1n+f)), Ls.at.u(1n+f)) : {U32.add(_, 1) == U32.add(Ls.At(f), 3) : U32}
  %Equal.sym(U32, Ls.At(f), Gr.U(Nat.double(f)), Ls.at.u(f)) : {U32.add(Gr.U(Nat.double(1n+f)), 1) == U32.add(_, 3) : U32}
  Gr.eq([f], [], Gr.G.a{Gr.G.n{Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}}, Gr.G.k{1}}, Gr.G.a{Gr.G.n{Li.E.d{Li.E.v{0n}}}, Gr.G.k{3}}, {==})

def words.of(+n: Lr.Nums, +f: Nat, +w: Nt.Wd, +l: U32, +h: U32, +v: Mm.Buffers, +hw: Lr.Is(n, w, l, h), x: Locals(Ls.At(f), l, h, v)) -> Ls.Words(E.Words(w), n, St.After(Er.Cs.c(Ls.At(f), l, h), v), 0, f):
  (a, (b, (c, d))) = x
  +u = St.After(Er.Cs.c(Ls.At(f), l, h), v)
  ((0, (Wt.High(Wt.Kind.opq(), 0), ((({==}, Unit{}), (Equal.sym(U32, Lr.Number(n, Cd.Word32.k{0}), 0, Ex.number.k(n, 0)), Equal.sym(U32, Lr.Number(n, Cd.Word32.k{Wt.High(Wt.Kind.opq(), 0)}), Wt.High(Wt.Kind.opq(), 0), Ex.number.k(n, Wt.High(Wt.Kind.opq(), 0))))), (a, b)))),
    ((l, (h, (hw, ((%Equal.sym(U32, Ls.At(1n+f), U32.add(Ls.At(f), 2), second(f)) : {Me.Read(u, 0, _) == Some{l} : Maybe<&2, U32>}; c), (%Equal.sym(U32, U32.add(Ls.At(1n+f), 1), U32.add(Ls.At(f), 3), third(f)) : {Me.Read(u, 0, _) == Some{h} : Maybe<&2, U32>}; d))))), Unit{}))

# LEMMA: they are a hole and the word w
def words(+n: Lr.Nums, +f: Nat, +w: Nt.Wd, +l: U32, +h: U32, +v: Mm.Buffers, +hw: Lr.Is(n, w, l, h), g: St.There(Er.Cs.c(Ls.At(f), l, h), v)) -> Ls.Words(E.Words(w), n, St.After(Er.Cs.c(Ls.At(f), l, h), v), 0, f):
  words.of(n, f, w, l, h, v, hw, locals(Ls.At(f), l, h, v, g))

# The variables of the frame
# --------------------------

def deep(+top: Nat) -> {U32.add(64, U32.mul(1, Gr.U(Nat.double(top)))) == Gr.U(Fp(top)) : U32}:
  %Equal.sym(U32, U32.mul(1, Gr.U(Nat.double(top))), Gr.U(Nat.double(top)), La.u32.mul1(Gr.U(Nat.double(top)))) : {U32.add(64, _) == Gr.U(Fp(top)) : U32}
  %Equal.sym(Nat, Fp(top), Nat.add(64n, Nat.double(top)), fp.is(top)) : {U32.add(64, Gr.U(Nat.double(top))) == Gr.U(_) : U32}
  link(64n, Nat.double(top))

def half(+top: Nat, +ft: Cc.Fits(Nat.double(top))) -> {Me.Bin.eval(Sh.Bin.shr{}, Gr.U(Nat.double(top)), 1) == Some{Gr.U(top)} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Bin.eval(Sh.Bin.shr{}, Gr.U(Nat.double(top)), 1), Some{O.Right(Gr.U(Nat.double(top)), 1n)}, Some{Gr.U(top)}, Wo.shr(Gr.U(Nat.double(top)), 1),
    Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, O.Right(Gr.U(Nat.double(top)), 1n), Gr.U(top),
      Equal.trans(U32, O.Right(Gr.U(Nat.double(top)), 1n), Gr.U(Q.half(Nat.double(top))), Gr.U(top), Fn.right(1n, Nat.double(top), ft), Equal.cong(Nat, U32, x => Gr.U(x), Q.half(Nat.double(top)), top, T.half.double(top)))))

def other(+top: Nat) -> {U32.add(Gr.U(Fp(top)), Gr.U(top)) == Gr.U(Fr.Alt(1n, top, False{})) : U32}:
  link(Fp(top), top)

def twice(+f: Nat) -> {O.Left(Gr.U(f), 1n) == Ls.At(f) : U32}:
  Equal.cong(U32, U32, x => O.Left(x, 1n), Gr.U(f), U32.from_nat(f), Equal.sym(U32, U32.from_nat(f), Gr.U(f), N.u32.from(f)))
