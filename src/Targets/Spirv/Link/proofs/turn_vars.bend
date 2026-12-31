# A turn of Scan.bulk: its variables, and the rules to run its code
# =================================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as Gr
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/bulk_spec.bend as B
import ../../Machine/proofs/bulk_slide.bend as Bs

def Vs() -> Data:
  List<&2, U32>

# The variables that a turn uses
# ------------------------------

type Ev is Data:
  Ev{next: U32, kl: U32, gl: U32, gh: U32, t: U32, two: U32, into: U32, cl: U32, ch: U32}

def Known(+vs0: Vs(), +vs: Vs(), e: Ev) -> Data:
  match e:
    case Ev{+next, +kl, +gl, +gh, +t, +two, +into, +cl, +ch}:
      K.P2(B.V(vs, Ma.Next(), next), K.P2(B.V(vs, Gr.KL(), kl), K.P2(B.V(vs, Gr.GL(), gl), K.P2(B.V(vs, Gr.GH(), gh), K.P2(B.V(vs, Gr.T(), t), K.P2(B.V(vs, Gr.T2(), two), K.P2(B.V(vs, Gr.U0(), into), K.P2(B.V(vs, Gr.CL(), cl), K.P2(B.V(vs, Gr.CH(), ch), {B.Scan.rest(vs) == B.Scan.rest(vs0) : Vs()})))))))))

def rest.with(+vs: Vs(), +vs0: Vs(), +i: U32, +x: U32, +h: {Bs.Has([Gr.KL(), Gr.KF(), Gr.GL(), Gr.GH(), Ma.Next(), Gr.CH(), Gr.T(), Gr.T2(), Gr.U0(), Gr.CL()], i) == True{} : Bool}, e: {B.Scan.rest(vs) == B.Scan.rest(vs0) : Vs()}) -> {B.Scan.rest(Bs.W(vs, i, x)) == B.Scan.rest(vs0) : Vs()}:
  Equal.trans(Vs(), Bs.Mask([Gr.KL(), Gr.KF(), Gr.GL(), Gr.GH(), Ma.Next(), Gr.CH(), Gr.T(), Gr.T2(), Gr.U0(), Gr.CL()], Bs.W(vs, i, x)), Bs.Mask([Gr.KL(), Gr.KF(), Gr.GL(), Gr.GH(), Ma.Next(), Gr.CH(), Gr.T(), Gr.T2(), Gr.U0(), Gr.CL()], vs), B.Scan.rest(vs0), Bs.mask.with([Gr.KL(), Gr.KF(), Gr.GL(), Gr.GH(), Ma.Next(), Gr.CH(), Gr.T(), Gr.T2(), Gr.U0(), Gr.CL()], vs, i, x, h), e)

def or.no(a: Bool, b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> K.P2({a == False{} : Bool}, {b == False{} : Bool}):
  match a:
    case True{}:
      K.ft(K.P2({True{} == False{} : Bool}, {b == False{} : Bool}), h)
    case False{}:
      ({==}, h)

def mask.at(xs: Vs(), +vs: Vs(), +i: U32, +h: {Bs.Has(xs, i) == False{} : Bool}) -> {Me.At(U32, Bs.Mask(xs, vs), i, 0) == Me.At(U32, vs, i, 0) : Maybe<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      +o = or.no(U32.is_eq(i, j), Bs.Has(rest, i), h)
      +a = K.p2.fst({U32.is_eq(i, j) == False{} : Bool}, {Bs.Has(rest, i) == False{} : Bool}, o)
      +b = K.p2.snd({U32.is_eq(i, j) == False{} : Bool}, {Bs.Has(rest, i) == False{} : Bool}, o)
      Equal.trans(Maybe<&2, U32>, Me.At(U32, Bs.Mask(rest, Bs.W(vs, j, 0)), i, 0), Me.At(U32, Bs.W(vs, j, 0), i, 0), Me.At(U32, vs, i, 0), mask.at(rest, Bs.W(vs, j, 0), i, b), Bs.with.other(vs, j, i, 0, 0, Bs.eq.flip(U32.is_eq(j, i), i, j, {==}, a)))

# a variable that a turn does not change
def fixed(+vs0: Vs(), +vs: Vs(), +i: U32, +a: U32, +n: {Bs.Has([Gr.KL(), Gr.KF(), Gr.GL(), Gr.GH(), Ma.Next(), Gr.CH(), Gr.T(), Gr.T2(), Gr.U0(), Gr.CL()], i) == False{} : Bool}, +e: {B.Scan.rest(vs) == B.Scan.rest(vs0) : Vs()}, h: B.V(vs0, i, a)) -> B.V(vs, i, a):
  K.trans4(Maybe<&2, U32>, Me.At(U32, vs, i, 0), Me.At(U32, B.Scan.rest(vs), i, 0), Me.At(U32, B.Scan.rest(vs0), i, 0), Me.At(U32, vs0, i, 0), Some{a}, Equal.sym(Maybe<&2, U32>, Me.At(U32, Bs.Mask([Gr.KL(), Gr.KF(), Gr.GL(), Gr.GH(), Ma.Next(), Gr.CH(), Gr.T(), Gr.T2(), Gr.U0(), Gr.CL()], vs), i, 0), Me.At(U32, vs, i, 0), mask.at([Gr.KL(), Gr.KF(), Gr.GL(), Gr.GH(), Ma.Next(), Gr.CH(), Gr.T(), Gr.T2(), Gr.U0(), Gr.CL()], vs, i, n)),
    Equal.cong(Vs(), Maybe<&2, U32>, z => Me.At(U32, z, i, 0), B.Scan.rest(vs), B.Scan.rest(vs0), e), mask.at([Gr.KL(), Gr.KF(), Gr.GL(), Gr.GH(), Ma.Next(), Gr.CH(), Gr.T(), Gr.T2(), Gr.U0(), Gr.CL()], vs0, i, n), h)

def set.next(+vs0: Vs(), +vs: Vs(), +next: U32, +kl: U32, +gl: U32, +gh: U32, +t: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +x: U32, kn: Known(vs0, vs, Ev{next, kl, gl, gh, t, two, into, cl, ch})) -> Known(vs0, Bs.W(vs, Ma.Next(), x), Ev{x, kl, gl, gh, t, two, into, cl, ch}):
  (+k_next, (+k_kl, (+k_gl, (+k_gh, (+k_t, (+k_two, (+k_into, (+k_cl, (+k_ch, +re))))))))) = kn
  (Bs.with.same(vs, Ma.Next(), 0, x, next, k_next), (Bs.v.other(vs, Ma.Next(), Gr.KL(), x, kl, {==}, k_kl), (Bs.v.other(vs, Ma.Next(), Gr.GL(), x, gl, {==}, k_gl), (Bs.v.other(vs, Ma.Next(), Gr.GH(), x, gh, {==}, k_gh), (Bs.v.other(vs, Ma.Next(), Gr.T(), x, t, {==}, k_t), (Bs.v.other(vs, Ma.Next(), Gr.T2(), x, two, {==}, k_two), (Bs.v.other(vs, Ma.Next(), Gr.U0(), x, into, {==}, k_into), (Bs.v.other(vs, Ma.Next(), Gr.CL(), x, cl, {==}, k_cl), (Bs.v.other(vs, Ma.Next(), Gr.CH(), x, ch, {==}, k_ch), rest.with(vs, vs0, Ma.Next(), x, {==}, re))))))))))

def get.next(+vs0: Vs(), +vs: Vs(), +next: U32, +kl: U32, +gl: U32, +gh: U32, +t: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, kn: Known(vs0, vs, Ev{next, kl, gl, gh, t, two, into, cl, ch})) -> B.V(vs, Ma.Next(), next):
  (+k_next, (+k_kl, (+k_gl, (+k_gh, (+k_t, (+k_two, (+k_into, (+k_cl, (+k_ch, +re))))))))) = kn
  k_next

def set.kl(+vs0: Vs(), +vs: Vs(), +next: U32, +kl: U32, +gl: U32, +gh: U32, +t: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +x: U32, kn: Known(vs0, vs, Ev{next, kl, gl, gh, t, two, into, cl, ch})) -> Known(vs0, Bs.W(vs, Gr.KL(), x), Ev{next, x, gl, gh, t, two, into, cl, ch}):
  (+k_next, (+k_kl, (+k_gl, (+k_gh, (+k_t, (+k_two, (+k_into, (+k_cl, (+k_ch, +re))))))))) = kn
  (Bs.v.other(vs, Gr.KL(), Ma.Next(), x, next, {==}, k_next), (Bs.with.same(vs, Gr.KL(), 0, x, kl, k_kl), (Bs.v.other(vs, Gr.KL(), Gr.GL(), x, gl, {==}, k_gl), (Bs.v.other(vs, Gr.KL(), Gr.GH(), x, gh, {==}, k_gh), (Bs.v.other(vs, Gr.KL(), Gr.T(), x, t, {==}, k_t), (Bs.v.other(vs, Gr.KL(), Gr.T2(), x, two, {==}, k_two), (Bs.v.other(vs, Gr.KL(), Gr.U0(), x, into, {==}, k_into), (Bs.v.other(vs, Gr.KL(), Gr.CL(), x, cl, {==}, k_cl), (Bs.v.other(vs, Gr.KL(), Gr.CH(), x, ch, {==}, k_ch), rest.with(vs, vs0, Gr.KL(), x, {==}, re))))))))))

def get.kl(+vs0: Vs(), +vs: Vs(), +next: U32, +kl: U32, +gl: U32, +gh: U32, +t: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, kn: Known(vs0, vs, Ev{next, kl, gl, gh, t, two, into, cl, ch})) -> B.V(vs, Gr.KL(), kl):
  (+k_next, (+k_kl, (+k_gl, (+k_gh, (+k_t, (+k_two, (+k_into, (+k_cl, (+k_ch, +re))))))))) = kn
  k_kl

def set.gl(+vs0: Vs(), +vs: Vs(), +next: U32, +kl: U32, +gl: U32, +gh: U32, +t: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +x: U32, kn: Known(vs0, vs, Ev{next, kl, gl, gh, t, two, into, cl, ch})) -> Known(vs0, Bs.W(vs, Gr.GL(), x), Ev{next, kl, x, gh, t, two, into, cl, ch}):
  (+k_next, (+k_kl, (+k_gl, (+k_gh, (+k_t, (+k_two, (+k_into, (+k_cl, (+k_ch, +re))))))))) = kn
  (Bs.v.other(vs, Gr.GL(), Ma.Next(), x, next, {==}, k_next), (Bs.v.other(vs, Gr.GL(), Gr.KL(), x, kl, {==}, k_kl), (Bs.with.same(vs, Gr.GL(), 0, x, gl, k_gl), (Bs.v.other(vs, Gr.GL(), Gr.GH(), x, gh, {==}, k_gh), (Bs.v.other(vs, Gr.GL(), Gr.T(), x, t, {==}, k_t), (Bs.v.other(vs, Gr.GL(), Gr.T2(), x, two, {==}, k_two), (Bs.v.other(vs, Gr.GL(), Gr.U0(), x, into, {==}, k_into), (Bs.v.other(vs, Gr.GL(), Gr.CL(), x, cl, {==}, k_cl), (Bs.v.other(vs, Gr.GL(), Gr.CH(), x, ch, {==}, k_ch), rest.with(vs, vs0, Gr.GL(), x, {==}, re))))))))))

def get.gl(+vs0: Vs(), +vs: Vs(), +next: U32, +kl: U32, +gl: U32, +gh: U32, +t: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, kn: Known(vs0, vs, Ev{next, kl, gl, gh, t, two, into, cl, ch})) -> B.V(vs, Gr.GL(), gl):
  (+k_next, (+k_kl, (+k_gl, (+k_gh, (+k_t, (+k_two, (+k_into, (+k_cl, (+k_ch, +re))))))))) = kn
  k_gl

def set.gh(+vs0: Vs(), +vs: Vs(), +next: U32, +kl: U32, +gl: U32, +gh: U32, +t: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +x: U32, kn: Known(vs0, vs, Ev{next, kl, gl, gh, t, two, into, cl, ch})) -> Known(vs0, Bs.W(vs, Gr.GH(), x), Ev{next, kl, gl, x, t, two, into, cl, ch}):
  (+k_next, (+k_kl, (+k_gl, (+k_gh, (+k_t, (+k_two, (+k_into, (+k_cl, (+k_ch, +re))))))))) = kn
  (Bs.v.other(vs, Gr.GH(), Ma.Next(), x, next, {==}, k_next), (Bs.v.other(vs, Gr.GH(), Gr.KL(), x, kl, {==}, k_kl), (Bs.v.other(vs, Gr.GH(), Gr.GL(), x, gl, {==}, k_gl), (Bs.with.same(vs, Gr.GH(), 0, x, gh, k_gh), (Bs.v.other(vs, Gr.GH(), Gr.T(), x, t, {==}, k_t), (Bs.v.other(vs, Gr.GH(), Gr.T2(), x, two, {==}, k_two), (Bs.v.other(vs, Gr.GH(), Gr.U0(), x, into, {==}, k_into), (Bs.v.other(vs, Gr.GH(), Gr.CL(), x, cl, {==}, k_cl), (Bs.v.other(vs, Gr.GH(), Gr.CH(), x, ch, {==}, k_ch), rest.with(vs, vs0, Gr.GH(), x, {==}, re))))))))))

def get.gh(+vs0: Vs(), +vs: Vs(), +next: U32, +kl: U32, +gl: U32, +gh: U32, +t: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, kn: Known(vs0, vs, Ev{next, kl, gl, gh, t, two, into, cl, ch})) -> B.V(vs, Gr.GH(), gh):
  (+k_next, (+k_kl, (+k_gl, (+k_gh, (+k_t, (+k_two, (+k_into, (+k_cl, (+k_ch, +re))))))))) = kn
  k_gh

def set.t(+vs0: Vs(), +vs: Vs(), +next: U32, +kl: U32, +gl: U32, +gh: U32, +t: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +x: U32, kn: Known(vs0, vs, Ev{next, kl, gl, gh, t, two, into, cl, ch})) -> Known(vs0, Bs.W(vs, Gr.T(), x), Ev{next, kl, gl, gh, x, two, into, cl, ch}):
  (+k_next, (+k_kl, (+k_gl, (+k_gh, (+k_t, (+k_two, (+k_into, (+k_cl, (+k_ch, +re))))))))) = kn
  (Bs.v.other(vs, Gr.T(), Ma.Next(), x, next, {==}, k_next), (Bs.v.other(vs, Gr.T(), Gr.KL(), x, kl, {==}, k_kl), (Bs.v.other(vs, Gr.T(), Gr.GL(), x, gl, {==}, k_gl), (Bs.v.other(vs, Gr.T(), Gr.GH(), x, gh, {==}, k_gh), (Bs.with.same(vs, Gr.T(), 0, x, t, k_t), (Bs.v.other(vs, Gr.T(), Gr.T2(), x, two, {==}, k_two), (Bs.v.other(vs, Gr.T(), Gr.U0(), x, into, {==}, k_into), (Bs.v.other(vs, Gr.T(), Gr.CL(), x, cl, {==}, k_cl), (Bs.v.other(vs, Gr.T(), Gr.CH(), x, ch, {==}, k_ch), rest.with(vs, vs0, Gr.T(), x, {==}, re))))))))))

def get.t(+vs0: Vs(), +vs: Vs(), +next: U32, +kl: U32, +gl: U32, +gh: U32, +t: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, kn: Known(vs0, vs, Ev{next, kl, gl, gh, t, two, into, cl, ch})) -> B.V(vs, Gr.T(), t):
  (+k_next, (+k_kl, (+k_gl, (+k_gh, (+k_t, (+k_two, (+k_into, (+k_cl, (+k_ch, +re))))))))) = kn
  k_t

def set.two(+vs0: Vs(), +vs: Vs(), +next: U32, +kl: U32, +gl: U32, +gh: U32, +t: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +x: U32, kn: Known(vs0, vs, Ev{next, kl, gl, gh, t, two, into, cl, ch})) -> Known(vs0, Bs.W(vs, Gr.T2(), x), Ev{next, kl, gl, gh, t, x, into, cl, ch}):
  (+k_next, (+k_kl, (+k_gl, (+k_gh, (+k_t, (+k_two, (+k_into, (+k_cl, (+k_ch, +re))))))))) = kn
  (Bs.v.other(vs, Gr.T2(), Ma.Next(), x, next, {==}, k_next), (Bs.v.other(vs, Gr.T2(), Gr.KL(), x, kl, {==}, k_kl), (Bs.v.other(vs, Gr.T2(), Gr.GL(), x, gl, {==}, k_gl), (Bs.v.other(vs, Gr.T2(), Gr.GH(), x, gh, {==}, k_gh), (Bs.v.other(vs, Gr.T2(), Gr.T(), x, t, {==}, k_t), (Bs.with.same(vs, Gr.T2(), 0, x, two, k_two), (Bs.v.other(vs, Gr.T2(), Gr.U0(), x, into, {==}, k_into), (Bs.v.other(vs, Gr.T2(), Gr.CL(), x, cl, {==}, k_cl), (Bs.v.other(vs, Gr.T2(), Gr.CH(), x, ch, {==}, k_ch), rest.with(vs, vs0, Gr.T2(), x, {==}, re))))))))))

def get.two(+vs0: Vs(), +vs: Vs(), +next: U32, +kl: U32, +gl: U32, +gh: U32, +t: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, kn: Known(vs0, vs, Ev{next, kl, gl, gh, t, two, into, cl, ch})) -> B.V(vs, Gr.T2(), two):
  (+k_next, (+k_kl, (+k_gl, (+k_gh, (+k_t, (+k_two, (+k_into, (+k_cl, (+k_ch, +re))))))))) = kn
  k_two

def set.into(+vs0: Vs(), +vs: Vs(), +next: U32, +kl: U32, +gl: U32, +gh: U32, +t: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +x: U32, kn: Known(vs0, vs, Ev{next, kl, gl, gh, t, two, into, cl, ch})) -> Known(vs0, Bs.W(vs, Gr.U0(), x), Ev{next, kl, gl, gh, t, two, x, cl, ch}):
  (+k_next, (+k_kl, (+k_gl, (+k_gh, (+k_t, (+k_two, (+k_into, (+k_cl, (+k_ch, +re))))))))) = kn
  (Bs.v.other(vs, Gr.U0(), Ma.Next(), x, next, {==}, k_next), (Bs.v.other(vs, Gr.U0(), Gr.KL(), x, kl, {==}, k_kl), (Bs.v.other(vs, Gr.U0(), Gr.GL(), x, gl, {==}, k_gl), (Bs.v.other(vs, Gr.U0(), Gr.GH(), x, gh, {==}, k_gh), (Bs.v.other(vs, Gr.U0(), Gr.T(), x, t, {==}, k_t), (Bs.v.other(vs, Gr.U0(), Gr.T2(), x, two, {==}, k_two), (Bs.with.same(vs, Gr.U0(), 0, x, into, k_into), (Bs.v.other(vs, Gr.U0(), Gr.CL(), x, cl, {==}, k_cl), (Bs.v.other(vs, Gr.U0(), Gr.CH(), x, ch, {==}, k_ch), rest.with(vs, vs0, Gr.U0(), x, {==}, re))))))))))

def get.into(+vs0: Vs(), +vs: Vs(), +next: U32, +kl: U32, +gl: U32, +gh: U32, +t: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, kn: Known(vs0, vs, Ev{next, kl, gl, gh, t, two, into, cl, ch})) -> B.V(vs, Gr.U0(), into):
  (+k_next, (+k_kl, (+k_gl, (+k_gh, (+k_t, (+k_two, (+k_into, (+k_cl, (+k_ch, +re))))))))) = kn
  k_into

def set.cl(+vs0: Vs(), +vs: Vs(), +next: U32, +kl: U32, +gl: U32, +gh: U32, +t: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +x: U32, kn: Known(vs0, vs, Ev{next, kl, gl, gh, t, two, into, cl, ch})) -> Known(vs0, Bs.W(vs, Gr.CL(), x), Ev{next, kl, gl, gh, t, two, into, x, ch}):
  (+k_next, (+k_kl, (+k_gl, (+k_gh, (+k_t, (+k_two, (+k_into, (+k_cl, (+k_ch, +re))))))))) = kn
  (Bs.v.other(vs, Gr.CL(), Ma.Next(), x, next, {==}, k_next), (Bs.v.other(vs, Gr.CL(), Gr.KL(), x, kl, {==}, k_kl), (Bs.v.other(vs, Gr.CL(), Gr.GL(), x, gl, {==}, k_gl), (Bs.v.other(vs, Gr.CL(), Gr.GH(), x, gh, {==}, k_gh), (Bs.v.other(vs, Gr.CL(), Gr.T(), x, t, {==}, k_t), (Bs.v.other(vs, Gr.CL(), Gr.T2(), x, two, {==}, k_two), (Bs.v.other(vs, Gr.CL(), Gr.U0(), x, into, {==}, k_into), (Bs.with.same(vs, Gr.CL(), 0, x, cl, k_cl), (Bs.v.other(vs, Gr.CL(), Gr.CH(), x, ch, {==}, k_ch), rest.with(vs, vs0, Gr.CL(), x, {==}, re))))))))))

def get.cl(+vs0: Vs(), +vs: Vs(), +next: U32, +kl: U32, +gl: U32, +gh: U32, +t: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, kn: Known(vs0, vs, Ev{next, kl, gl, gh, t, two, into, cl, ch})) -> B.V(vs, Gr.CL(), cl):
  (+k_next, (+k_kl, (+k_gl, (+k_gh, (+k_t, (+k_two, (+k_into, (+k_cl, (+k_ch, +re))))))))) = kn
  k_cl

def set.ch(+vs0: Vs(), +vs: Vs(), +next: U32, +kl: U32, +gl: U32, +gh: U32, +t: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +x: U32, kn: Known(vs0, vs, Ev{next, kl, gl, gh, t, two, into, cl, ch})) -> Known(vs0, Bs.W(vs, Gr.CH(), x), Ev{next, kl, gl, gh, t, two, into, cl, x}):
  (+k_next, (+k_kl, (+k_gl, (+k_gh, (+k_t, (+k_two, (+k_into, (+k_cl, (+k_ch, +re))))))))) = kn
  (Bs.v.other(vs, Gr.CH(), Ma.Next(), x, next, {==}, k_next), (Bs.v.other(vs, Gr.CH(), Gr.KL(), x, kl, {==}, k_kl), (Bs.v.other(vs, Gr.CH(), Gr.GL(), x, gl, {==}, k_gl), (Bs.v.other(vs, Gr.CH(), Gr.GH(), x, gh, {==}, k_gh), (Bs.v.other(vs, Gr.CH(), Gr.T(), x, t, {==}, k_t), (Bs.v.other(vs, Gr.CH(), Gr.T2(), x, two, {==}, k_two), (Bs.v.other(vs, Gr.CH(), Gr.U0(), x, into, {==}, k_into), (Bs.v.other(vs, Gr.CH(), Gr.CL(), x, cl, {==}, k_cl), (Bs.with.same(vs, Gr.CH(), 0, x, ch, k_ch), rest.with(vs, vs0, Gr.CH(), x, {==}, re))))))))))

def get.ch(+vs0: Vs(), +vs: Vs(), +next: U32, +kl: U32, +gl: U32, +gh: U32, +t: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, kn: Known(vs0, vs, Ev{next, kl, gl, gh, t, two, into, cl, ch})) -> B.V(vs, Gr.CH(), ch):
  (+k_next, (+k_kl, (+k_gl, (+k_gh, (+k_t, (+k_two, (+k_into, (+k_cl, (+k_ch, +re))))))))) = kn
  k_ch

def get.rest(+vs0: Vs(), +vs: Vs(), +next: U32, +kl: U32, +gl: U32, +gh: U32, +t: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, kn: Known(vs0, vs, Ev{next, kl, gl, gh, t, two, into, cl, ch})) -> {B.Scan.rest(vs) == B.Scan.rest(vs0) : Vs()}:
  (+k_next, (+k_kl, (+k_gl, (+k_gh, (+k_t, (+k_two, (+k_into, (+k_cl, (+k_ch, +re))))))))) = kn
  re

# the variables are there
def Start(+vs: Vs()) -> Data:
  Sigma<&2, &2, Ev, +e => Known(vs, vs, e)>

def start.of(+vs: Vs(), h0: Bs.Some.at(vs, Ma.Next(), 0), h1: Bs.Some.at(vs, Gr.KL(), 0), h2: Bs.Some.at(vs, Gr.GL(), 0), h3: Bs.Some.at(vs, Gr.GH(), 0), h4: Bs.Some.at(vs, Gr.T(), 0), h5: Bs.Some.at(vs, Gr.T2(), 0), h6: Bs.Some.at(vs, Gr.U0(), 0), h7: Bs.Some.at(vs, Gr.CL(), 0), h8: Bs.Some.at(vs, Gr.CH(), 0)) -> Start(vs):
  (+next, +h_next) = h0
  (+kl, +h_kl) = h1
  (+gl, +h_gl) = h2
  (+gh, +h_gh) = h3
  (+t, +h_t) = h4
  (+two, +h_two) = h5
  (+into, +h_into) = h6
  (+cl, +h_cl) = h7
  (+ch, +h_ch) = h8
  (Ev{next, kl, gl, gh, t, two, into, cl, ch}, (h_next, (h_kl, (h_gl, (h_gh, (h_t, (h_two, (h_into, (h_cl, (h_ch, {==}))))))))))

def start(+vs: Vs(), +h: {Nat.is_lt(U32.to_nat(Gr.Vars()), List.length(&2, U32, vs)) == True{} : Bool}) -> Start(vs):
  start.of(vs, Bs.var.at(U32.to_nat(Ma.Next()), vs, Ma.Next(), {==}, {==}, h), Bs.var.at(U32.to_nat(Gr.KL()), vs, Gr.KL(), {==}, {==}, h), Bs.var.at(U32.to_nat(Gr.GL()), vs, Gr.GL(), {==}, {==}, h), Bs.var.at(U32.to_nat(Gr.GH()), vs, Gr.GH(), {==}, {==}, h), Bs.var.at(U32.to_nat(Gr.T()), vs, Gr.T(), {==}, {==}, h), Bs.var.at(U32.to_nat(Gr.T2()), vs, Gr.T2(), {==}, {==}, h), Bs.var.at(U32.to_nat(Gr.U0()), vs, Gr.U0(), {==}, {==}, h), Bs.var.at(U32.to_nat(Gr.CL()), vs, Gr.CL(), {==}, {==}, h), Bs.var.at(U32.to_nat(Gr.CH()), vs, Gr.CH(), {==}, {==}, h))

# Rules
# -----

# the code c ends with ws and m2, from the variables vs and the buffers m
def Does(+c: Sh.Code, +vs: Vs(), +m: Mm.Buffers, +ws: Vs(), +m2: Mm.Buffers) -> Data:
  {R.Run(c, 0, 0, vs, m) == Some{Me.St{ws, m2}} : R.End()}

def stop(+vs: Vs(), +m: Mm.Buffers) -> Does(Ma.End(), vs, m, vs, m):
  {==}

def let(+i: U32, +e: Sh.Exp, +c: Sh.Code, +vs: Vs(), +m: Mm.Buffers, +x: U32, +ws: Vs(), +m2: Mm.Buffers, g: R.Is(e, vs, m, x), h: Does(c, Bs.W(vs, i, x), m, ws, m2)) -> Does(Ma.Let(i, e, c), vs, m, ws, m2):
  R.set(r => {r == Some{Me.St{ws, m2}} : R.End()}, i, e, c, 0, 0, vs, m, x, g, h)

def put(+b: U32, +at: Sh.Exp, +e: Sh.Exp, +c: Sh.Code, +vs: Vs(), +m: Mm.Buffers, +j: U32, +x: U32, +m1: Mm.Buffers, +ws: Vs(), +m2: Mm.Buffers, g: R.Is(at, vs, m, j), h: R.Is(e, vs, m, x), w: {Me.Write(m, b, j, x) == Some{m1} : Maybe<&2, Mm.Buffers>}, k: Does(c, vs, m1, ws, m2)) ->
  Does(Ma.Put(b, at, e, c), vs, m, ws, m2):
  R.put(r => {r == Some{Me.St{ws, m2}} : R.End()}, b, at, e, c, 0, 0, vs, m, j, x, m1, g, h, w, k)

def yes(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +c: Sh.Code, +vs: Vs(), +m: Mm.Buffers, +x: U32, +us: Vs(), +m1: Mm.Buffers, +ws: Vs(), +m2: Mm.Buffers, g: R.Is(t, vs, m, x), +n: {U32.is_ne(x, 0) == True{} : Bool}, h: Does(a, vs, m, us, m1), k: Does(c, us, m1, ws, m2)) -> Does(Sh.Code.if{t, a, b, c}, vs, m, ws, m2):
  R.if.yes(r => {r == Some{Me.St{ws, m2}} : R.End()}, t, a, b, c, 0, 0, vs, m, x, g, n, R.then(r => {r == Some{Me.St{ws, m2}} : R.End()}, R.Run(a, 0, 0, vs, m), c, 0, 0, us, m1, h, k))

def no(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +c: Sh.Code, +vs: Vs(), +m: Mm.Buffers, +x: U32, +us: Vs(), +m1: Mm.Buffers, +ws: Vs(), +m2: Mm.Buffers, g: R.Is(t, vs, m, x), +n: {U32.is_ne(x, 0) == False{} : Bool}, h: Does(b, vs, m, us, m1), k: Does(c, us, m1, ws, m2)) -> Does(Sh.Code.if{t, a, b, c}, vs, m, ws, m2):
  R.if.no(r => {r == Some{Me.St{ws, m2}} : R.End()}, t, a, b, c, 0, 0, vs, m, x, g, n, R.then(r => {r == Some{Me.St{ws, m2}} : R.End()}, R.Run(b, 0, 0, vs, m), c, 0, 0, us, m1, h, k))

def seq(+a: Sh.Code, +c: Sh.Code, +vs: Vs(), +m: Mm.Buffers, +us: Vs(), +m1: Mm.Buffers, +ws: Vs(), +m2: Mm.Buffers, h: Does(a, vs, m, us, m1), k: Does(c, us, m1, ws, m2)) -> Does(Gr.Seq(a, c), vs, m, ws, m2):
  yes(Ma.K(1), a, Ma.End(), c, vs, m, 1, us, m1, ws, m2, {==}, {==}, h, k)
