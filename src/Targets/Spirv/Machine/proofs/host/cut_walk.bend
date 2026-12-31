import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../Model/impl.bend as Sv
import ../../../Model/shared/memory.bend as Mm
import ../../../Shader/proofs/code.bend as C
import ../../../Shader/proofs/meaning.bend as Me
import ../../impl.bend as Ma
import ../checks.bend as Ck
import ../cut.bend as Cu
import ../may_early.bend as Ea
import ../together.bend as T
import ../together_marks.bend as Tm
import ../together_same.bend as Sm
import ../../../Shader/proofs/shader.bend as S
import ./low.bend as Lo
import ./may_walk.bend as Mw
import ./model.bend as Md
import ./sure.bend as Su
import ./walk.bend as Hw

# How far the turns of a lane read
# ================================
#
# A lane without a host makes the way of ./may_walk.bend from buffers u, whose control ends after z words. m is u with more words in control. LEMMA seen: then it makes the same way from m, and each turn of this way touches of control only
# words before z, and only such as a turn may touch (Fine). So it is enough that the program runs in a control that ends where its frames end.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# what a turn touches
def Fine(+z: U32, +vs: Hw.Vs(), +v: Mm.Buffers) -> Data:
  K.P2(Mw.May(vs, v), Yes(Cu.Each(Su.Turn.touches(vs, v), z)))

# j turns and ends of dispatches
def Seen(j: Nat, +z: U32, +vs: Hw.Vs(), +v: Mm.Buffers, +most: U32, +ws: Hw.Vs(), +w: Mm.Buffers) -> Data:
  match j:
    case 0n:
      K.P2({vs == ws : Hw.Vs()}, {v == w : Mm.Buffers})
    case 1n+k:
      Sigma<&2, &2, Hw.Vs(), us => Sigma<&2, &2, Mm.Buffers, u => K.P2(Sigma<&2, &2, Bool, b => Bool.pick(Data, b, K.P2(Hw.Turned(vs, v, us, u), Fine(z, vs, v)), Hw.Gap(vs, v, most, us, u))>, Seen(k, z, us, u, most, ws, w))>>

# One step on both
# ----------------

def Step(+z: U32, +vs: Hw.Vs(), +m: Mm.Buffers, +most: U32, +us: Hw.Vs(), +u2: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, m2 => K.P2(Sigma<&2, &2, Bool, b => Bool.pick(Data, b, K.P2(Hw.Turned(vs, m, us, m2), Fine(z, vs, m)), Hw.Gap(vs, m, most, us, m2))>, Cu.Cut(z, u2, m2))>

def turned.of(+z: U32, +vs: Hw.Vs(), +u: Mm.Buffers, +m: Mm.Buffers, +most: U32, +us: Hw.Vs(), +u2: Mm.Buffers, +o: Mw.May(vs, u), h: Cu.Ran(z, Ma.Turn(), 0, 0, 0, vs, u, m, Me.St{us, u2})) -> Step(z, vs, m, most, us, u2):
  match h:
    case Tuple{+m2, Tuple{e, Tuple{a, Tuple{+t, +i}}}}:
      (m2, ((True{}, (e, ((%t : {Ea.Touches.may(Su.Turn.two(vs), _) == True{} : Bool}; o), (%t : Yes(Cu.Each(_, z)); i)))), a))

def turned(+z: U32, +vs: Hw.Vs(), +u: Mm.Buffers, +m: Mm.Buffers, +most: U32, +us: Hw.Vs(), +u2: Mm.Buffers, +a: Cu.Cut(z, u, m), +e: Hw.Turned(vs, u, us, u2), +o: Mw.May(vs, u)) -> Step(z, vs, m, most, us, u2):
  turned.of(z, vs, u, m, most, us, u2, o, Cu.code(Ma.Turn(), z, 0, 0, 0, vs, u, m, Me.St{us, u2}, {==}, a, e))

# What the host reads and writes
# ------------------------------

def big(+z: U32, +u: Mm.Buffers, +m: Mm.Buffers, a: Cu.Cut(z, u, m), +g: Yes(U32.is_lt(127, z))) -> Lo.Big(u):
  match a:
    case Tuple{+s, _}:
      (z, (s, g))

def Same(+u: Mm.Buffers, +m: Mm.Buffers, +i: U32) -> Data:
  {Sv.Spirv.control(u, i) == Sv.Spirv.control(m, i) : U32}

def control.of(q: Maybe<&2, U32>, +u: Mm.Buffers, +m: Mm.Buffers, +i: U32, +e: {Me.Read(u, 0, i) == q : Maybe<&2, U32>}, +f: {Me.Read(u, 0, i) == Me.Read(m, 0, i) : Maybe<&2, U32>}, h: Yes(Maybe.is_some(&2, U32, q))) -> Same(u, m, i):
  match q:
    case None{}:
      K.ff(Same(u, m, i), h)
    case Some{+x}:
      Equal.trans(U32, Sv.Spirv.control(u, i), x, Sv.Spirv.control(m, i), Lo.control(u, i, x, e),
        Equal.sym(U32, Sv.Spirv.control(m, i), x, Lo.control(m, i, x, Equal.trans(Maybe<&2, U32>, Me.Read(m, 0, i), Me.Read(u, 0, i), Some{x}, Equal.sym(Maybe<&2, U32>, Me.Read(u, 0, i), Me.Read(m, 0, i), f), e))))

def there(+z: U32, +u: Mm.Buffers, +m: Mm.Buffers, +i: U32, +a: Cu.Cut(z, u, m), +g: Yes(U32.is_lt(127, z)), +l: Yes(U32.is_lt(i, 127))) -> Yes(Maybe.is_some(&2, U32, Me.Read(u, 0, i))):
  +u2 = Sv.Spirv.with_control(u, i, 0)
  K.p2.snd(Sm.Wrote(u, 0, i, 0, u2), Yes(Maybe.is_some(&2, U32, Me.Read(u, 0, i))), Sm.wrote(Mm.Buffers.at(u, 0), u, 0, i, 0, u2, {==}, Lo.wrote(u, i, 0, big(z, u, m, a, g), l)))

def control(+z: U32, +u: Mm.Buffers, +m: Mm.Buffers, +i: U32, +a: Cu.Cut(z, u, m), +g: Yes(U32.is_lt(127, z)), +l: Yes(U32.is_lt(i, 127))) -> Same(u, m, i):
  +r = there(z, u, m, i, a, g, l)
  control.of(Me.Read(u, 0, i), u, m, i, {==}, K.p2.fst({Me.Read(u, 0, i) == Me.Read(m, 0, i) : Maybe<&2, U32>}, Yes(Bool.not(U32.is_eq(0, 0)) || U32.is_lt(i, z)), Cu.same(z, u, m, 0, i, {==}, a, r)), r)

def put.of(+z: U32, +u: Mm.Buffers, +m: Mm.Buffers, +i: U32, +x: U32, h: K.P2(Cu.Wrote(z, m, 0, i, x, Sv.Spirv.with_control(u, i, x)), Yes(Cu.In(z, T.Touch{True{}, 0, i})))) -> Cu.Cut(z, Sv.Spirv.with_control(u, i, x), Sv.Spirv.with_control(m, i, x)):
  match h:
    case Tuple{Tuple{+m2, Tuple{+e, a}}, _}:
      %Equal.sym(Mm.Buffers, Sv.Spirv.with_control(m, i, x), m2, Lo.with.of(Mm.Buffers.at(m, 0), m, i, x, m2, e)) : Cu.Cut(z, Sv.Spirv.with_control(u, i, x), _)
      a

def put(+z: U32, +u: Mm.Buffers, +m: Mm.Buffers, +i: U32, +x: U32, +a: Cu.Cut(z, u, m), +g: Yes(U32.is_lt(127, z)), +l: Yes(U32.is_lt(i, 127))) -> Cu.Cut(z, Sv.Spirv.with_control(u, i, x), Sv.Spirv.with_control(m, i, x)):
  put.of(z, u, m, i, x, Cu.write(z, u, m, 0, i, x, Sv.Spirv.with_control(u, i, x), {==}, a, Lo.wrote(u, i, x, big(z, u, m, a, g), l)))

# The end of a dispatch
# ---------------------

def Served(+z: U32, +m: Mm.Buffers, +most: U32, +u2: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, m2 => K.P2(Hw.Host(m, most, m2), Cu.Cut(z, u2, m2))>

def Asks(b: Bool, +m: Mm.Buffers, +most: U32, +u: Mm.Buffers) -> Data:
  Bool.pick(Data, b, K.P2({Sv.Spirv.control(m, 0) == 0 : U32}, {u == m : Mm.Buffers}), K.P2({Sv.Spirv.control(m, 0) == 4 : U32}, Sigma<&2, &2, U32, n => Sigma<&2, &2, Maybe<&2, Nat>, x => {Md.Granted(m, Sv.Spirv.control(m, 3), n, x, most) == Some{u} : Maybe<&2, Mm.Buffers>}>>))

def host.of(b: Bool, +z: U32, +u: Mm.Buffers, +m: Mm.Buffers, +most: U32, +u2: Mm.Buffers, +hh: {Md.Has.host(most) == False{} : Bool}, +a: Cu.Cut(z, u, m), +g: Yes(U32.is_lt(127, z)), h: Asks(b, u, most, u2)) -> Served(z, m, most, u2):
  match b h:
    case True{} Tuple{+o, +e}:
      (m, ((True{}, ((%control(z, u, m, 0, a, g, {==}) : {_ == 0 : U32}; o), {==})), (%Equal.sym(Mm.Buffers, u2, u, e) : Cu.Cut(z, _, m); a)))
    case False{} Tuple{+o, Tuple{+n, Tuple{+x, +e}}}:
      +m2 = Sv.Spirv.with_control(m, 4, 0)
      +f = {(%Md.granted.none(u, Sv.Spirv.control(u, 3), n, x, most, hh) : {_ == Some{u2} : Maybe<&2, Mm.Buffers>}; e) : {Some{Sv.Spirv.with_control(u, 4, 0)} == Some{u2} : Maybe<&2, Mm.Buffers>}}
      (m2, ((False{}, ((%control(z, u, m, 0, a, g, {==}) : {_ == 4 : U32}; o), (n, (x, Md.granted.none(m, Sv.Spirv.control(m, 3), n, x, most, hh))))),
        (%K.some.inj(Mm.Buffers, Sv.Spirv.with_control(u, 4, 0), u2, f) : Cu.Cut(z, _, m2); put(z, u, m, 4, 0, a, g, {==}))))

def host(+z: U32, +u: Mm.Buffers, +m: Mm.Buffers, +most: U32, +u2: Mm.Buffers, +hh: {Md.Has.host(most) == False{} : Bool}, +a: Cu.Cut(z, u, m), +g: Yes(U32.is_lt(127, z)), h: Hw.Host(u, most, u2)) -> Served(z, m, most, u2):
  match h:
    case Tuple{+b, k}:
      host.of(b, z, u, m, most, u2, hh, a, g, k)

def loaded(+z: U32, +vs: Hw.Vs(), +m: Mm.Buffers, +most: U32, +us: Hw.Vs(), +u2: Mm.Buffers, +xs: Hw.Vs(), +m1: Mm.Buffers, +h1: Mm.Buffers, +t: Nat, +r1: {Me.Code.run(Ck.Z(Ma.Machine.shader()), 0, 0, 0, vs, m) == Some{Me.St{xs, m1}} : Hw.MS()}, +k: Hw.Host(m1, most, h1), +u1: Mm.Buffers,
  h: Cu.Ran(z, Ck.A(Ma.Machine.shader()), 0, 0, 0, S.Zeros(28n), Md.Ready(u1, t), Md.Ready(h1, t), Me.St{us, u2})) -> Step(z, vs, m, most, us, u2):
  match h:
    case Tuple{+m2, Tuple{e, Tuple{a, _}}}:
      (m2, ((False{}, (xs, (m1, (h1, (t, (r1, (k, e))))))), a))

def served(+z: U32, +vs: Hw.Vs(), +m: Mm.Buffers, +most: U32, +us: Hw.Vs(), +u2: Mm.Buffers, +xs: Hw.Vs(), +m1: Mm.Buffers, +t: Nat, +u1: Mm.Buffers, +g: Yes(U32.is_lt(127, z)), +r1: {Me.Code.run(Ck.Z(Ma.Machine.shader()), 0, 0, 0, vs, m) == Some{Me.St{xs, m1}} : Hw.MS()},
  +l: {Md.Load(Md.Ready(u1, t)) == Some{Me.St{us, u2}} : Hw.MS()}, h: Served(z, m1, most, u1)) -> Step(z, vs, m, most, us, u2):
  match h:
    case Tuple{+h1, Tuple{+k, +a}}:
      +b = put(z, Sv.Spirv.with_control(u1, 0, 0), Sv.Spirv.with_control(h1, 0, 0), 2, U32.from_nat(t), put(z, u1, h1, 0, 0, a, g, {==}), g, {==})
      loaded(z, vs, m, most, us, u2, xs, m1, h1, t, r1, k, u1, Cu.code(Ck.A(Ma.Machine.shader()), z, 0, 0, 0, S.Zeros(28n), Md.Ready(u1, t), Md.Ready(h1, t), Me.St{us, u2}, {==}, b, l))

def saved(+z: U32, +vs: Hw.Vs(), +u: Mm.Buffers, +m: Mm.Buffers, +most: U32, +us: Hw.Vs(), +u2: Mm.Buffers, +xs: Hw.Vs(), +v1: Mm.Buffers, +t: Nat, +u1: Mm.Buffers, +hh: {Md.Has.host(most) == False{} : Bool}, +g: Yes(U32.is_lt(127, z)), +k: Hw.Host(v1, most, u1), +l: {Md.Load(Md.Ready(u1, t)) == Some{Me.St{us, u2}} : Hw.MS()},
  h: Cu.Ran(z, Ck.Z(Ma.Machine.shader()), 0, 0, 0, vs, u, m, Me.St{xs, v1})) -> Step(z, vs, m, most, us, u2):
  match h:
    case Tuple{+m1, Tuple{+e, Tuple{+a, _}}}:
      served(z, vs, m, most, us, u2, xs, m1, t, u1, g, e, l, host(z, v1, m1, most, u1, hh, a, g, k))

def gap(+z: U32, +vs: Hw.Vs(), +u: Mm.Buffers, +m: Mm.Buffers, +most: U32, +us: Hw.Vs(), +u2: Mm.Buffers, +hh: {Md.Has.host(most) == False{} : Bool}, +g: Yes(U32.is_lt(127, z)), +a: Cu.Cut(z, u, m), h: Hw.Gap(vs, u, most, us, u2)) -> Step(z, vs, m, most, us, u2):
  match h:
    case Tuple{+xs, Tuple{+v1, Tuple{+u1, Tuple{+t, Tuple{+e, Tuple{+k, +l}}}}}}:
      saved(z, vs, u, m, most, us, u2, xs, v1, t, u1, hh, g, k, l, Cu.code(Ck.Z(Ma.Machine.shader()), z, 0, 0, 0, vs, u, m, Me.St{xs, v1}, {==}, a, e))

def step(b: Bool, +z: U32, +vs: Hw.Vs(), +u: Mm.Buffers, +m: Mm.Buffers, +most: U32, +us: Hw.Vs(), +u2: Mm.Buffers, +hh: {Md.Has.host(most) == False{} : Bool}, +g: Yes(U32.is_lt(127, z)), +a: Cu.Cut(z, u, m), h: Bool.pick(Data, b, K.P2(Hw.Turned(vs, u, us, u2), Mw.May(vs, u)), Hw.Gap(vs, u, most, us, u2))) -> Step(z, vs, m, most, us, u2):
  match b h:
    case True{} Tuple{e, o}:
      turned(z, vs, u, m, most, us, u2, a, e, o)
    case False{} k:
      gap(z, vs, u, m, most, us, u2, hh, g, a, k)

# All steps
# ---------

def Way(+j: Nat, +z: U32, +vs: Hw.Vs(), +m: Mm.Buffers, +most: U32, +ws: Hw.Vs(), +w: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, w2 => K.P2(Seen(j, z, vs, m, most, ws, w2), Cu.Cut(z, w, w2))>

def way.con(+k: Nat, +z: U32, +vs: Hw.Vs(), +m: Mm.Buffers, +most: U32, +ws: Hw.Vs(), +w: Mm.Buffers, +us: Hw.Vs(), +m2: Mm.Buffers, l: Sigma<&2, &2, Bool, b => Bool.pick(Data, b, K.P2(Hw.Turned(vs, m, us, m2), Fine(z, vs, m)), Hw.Gap(vs, m, most, us, m2))>, h: Way(k, z, us, m2, most, ws, w)) -> Way(1n+k, z, vs, m, most, ws, w):
  match h:
    case Tuple{+w2, Tuple{s, a}}:
      (w2, ((us, (m2, (l, s))), a))

def way.go(+k: Nat, +z: U32, +vs: Hw.Vs(), +m: Mm.Buffers, +most: U32, +ws: Hw.Vs(), +w: Mm.Buffers, +us: Hw.Vs(), +u2: Mm.Buffers, h: Step(z, vs, m, most, us, u2), go: @+m2: Mm.Buffers -> @+a: Cu.Cut(z, u2, m2) -> Way(k, z, us, m2, most, ws, w)) -> Way(1n+k, z, vs, m, most, ws, w):
  match h:
    case Tuple{+m2, Tuple{l, +a}}:
      way.con(k, z, vs, m, most, ws, w, us, m2, l, go(m2)(a))

# LEMMA
def seen(j: Nat, +z: U32, +vs: Hw.Vs(), +u: Mm.Buffers, +m: Mm.Buffers, +most: U32, +ws: Hw.Vs(), +w: Mm.Buffers, +hh: {Md.Has.host(most) == False{} : Bool}, +g: Yes(U32.is_lt(127, z)), +a: Cu.Cut(z, u, m), h: Mw.Walk(j, vs, u, most, ws, w)) -> Way(j, z, vs, m, most, ws, w):
  match j h:
    case 0n Tuple{e, +f}:
      (m, ((e, {==}), (%f : Cu.Cut(z, _, m); a)))
    case 1n+(+k) Tuple{+us, Tuple{+u2, Tuple{Tuple{+b, l}, n}}}:
      way.go(k, z, vs, m, most, ws, w, us, u2, step(b, z, vs, u, m, most, us, u2, hh, g, a, l), +m2 => +a2 => seen(k, z, us, u2, m2, most, ws, w, hh, g, a2, n))
