# The entries of a lane whose last frame is done
# ==============================================
#
# A turn of the kind joins has the phase 1, and the phase is not 0 only when all entries are taken: as many as the lane watches. LEMMA same: so at the phase 1 the count of the entries is that of the frames that came back.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_empty.bend as Em
import ./lanes_inside_phase.bend as Ip
import ./lanes_kinds.bend as Kd
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as L
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_turn_last.bend as Tl
import ./lanes_value_deed.bend as Vd

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def zero(b: Bool) -> {Me.Bin.eval(Sh.Bin.and{}, Me.Bit(b), Me.Bit(False{})) == Some{0} : Mu()}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def not.all(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +e: U32, +f: U32, +ne: {U32.is_eq(e, f) == False{} : Bool}, +he: S.Vars.has(vs, G.Ent(), e), +hf: S.Vars.has(vs, G.Fc(), f)) -> {Ip.Eval(Ip.All(), n, vs, bs) == Some{0} : Mu()}:
  Ko.two(Sh.Bin.and{}, Ma.Ne(G.V(G.Ent()), G.K(0)), Ma.Eq(G.V(G.Ent()), G.V(G.Fc())), n, vs, bs, Me.Bit(U32.is_ne(e, 0)), Me.Bit(False{}), 0, Ko.two(Sh.Bin.ne{}, G.V(G.Ent()), G.K(0), n, vs, bs, e, 0, Me.Bit(U32.is_ne(e, 0)), he, {==}, {==}),
    (%ne : {Ip.Eval(Ma.Eq(G.V(G.Ent()), G.V(G.Fc())), n, vs, bs) == Some{Me.Bit(_)} : Mu()}; Ko.two(Sh.Bin.eq{}, G.V(G.Ent()), G.V(G.Fc()), n, vs, bs, e, f, Me.Bit(U32.is_eq(e, f)), he, hf, {==})), zero(U32.is_ne(e, 0)))

def cases(b: Bool, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +l: Tl.Long(Me.St{vs, bs}), +e: {U32.is_eq(T.D(vs, G.Ent()), T.D(vs, G.Fc())) == b : Bool}, +p: {T.D(vs, G.Phase()) == 1 : U32}, +k: L.Stays(L.Phase.code(), n, Me.St{vs, bs})) -> {T.D(vs, G.Ent()) == T.D(vs, G.Fc()) : U32}:
  match b:
    case True{}:
      Q.eq.of(T.D(vs, G.Ent()), T.D(vs, G.Fc()), e)
    case False{}:
      +r = T.room(vs, l)
      K.ft({T.D(vs, G.Ent()) == T.D(vs, G.Fc()) : U32}, (%Equal.trans(U32, 1, T.D(vs, G.Phase()), 0, Equal.sym(U32, T.D(vs, G.Phase()), 1, p), Em.phase.of(n, vs, bs, not.all(n, vs, bs, T.D(vs, G.Ent()), T.D(vs, G.Fc()), e, T.held(vs, G.Ent(), r, {==}), T.held(vs, G.Fc(), r, {==})), Ip.knew(n, vs, bs, r, k))) : {U32.is_eq(_, 0) == False{} : Bool}; {==}))

# LEMMA
def same(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +l: Tl.Long(Me.St{vs, bs}), +p: {T.D(vs, G.Phase()) == 1 : U32}, +k: L.Stays(L.Phase.code(), n, Me.St{vs, bs})) -> {T.D(vs, G.Ent()) == T.D(vs, G.Fc()) : U32}:
  cases(U32.is_eq(T.D(vs, G.Ent()), T.D(vs, G.Fc())), n, vs, bs, l, {==}, p, k)

# LEMMA: the phase of a turn of the kind joins
def phase(+n: U32, +x: Me.St, h: Vd.Deeds(5n, n, x)) -> {Vd.D(x, G.Phase()) == 1 : U32}:
  match h:
    case Tuple{_, Tuple{_, Tuple{+p, _}}}:
      Equal.trans(U32, Vd.D(x, G.Phase()), Vd.D(Kd.Fetched(n, x), G.Phase()), 1, Equal.sym(U32, Vd.D(Kd.Fetched(n, x), G.Phase()), Vd.D(x, G.Phase()), Vd.stay(L.Fetch.code(), n, x, G.Phase(), {==})), Q.eq.of(Vd.D(Kd.Fetched(n, x), G.Phase()), 1, p))
