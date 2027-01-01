# The first lane writes its wish only while pieces may be given away
# ==================================================================
#
# The lanes may turn, while a lane asks for a turn soon (Soon of ../../Machine/group.bend), and is not bare. Then the first lane may give pieces away (Allowed is not 0), and so its mode is many (Wants of ./lanes_lane.bend).
# LEMMA many: then the slice has the mode many.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/bools.bend as Bl
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/known_control.bend as Kc
import ../../Machine/proofs/leaves.bend as Lv
import ../../Machine/proofs/lets.bend as Lt
import ../../Machine/proofs/names.bend as Na
import ../../Machine/proofs/pass_far.bend as Pf
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/top_twice.bend as Tw
import ./lanes_lane.bend as L
import ./lanes_end_facts.bend as Ef
import ./lanes_lane_ends.bend as En
import ./lanes_shows_asked.bend as Ak
import ./lanes_lane_quiet.bend as Lq
import ./lanes_state.bend as S

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

# The question
# ------------

def Fc.ready() -> Sh.Exp:
  Ma.And(Ma.Eq(G.V(G.Fc()), G.V(G.Ripe())), Ma.Lt(G.V(G.Fc()), G.V(G.Aged())))

def May() -> Sh.Exp:
  Ma.And(Ma.Ne(G.V(G.Allowed()), G.K(0)), Ma.Eq(G.V(G.Spec()), G.K(0)))

def Rests() -> Sh.Exp:
  Ma.And(Ma.Eq(G.V(G.Flat()), G.K(0)), Ma.Lt(G.V(Ma.Left()), G.K(G.Soon.turns())))

def Ev(+e: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers) -> Mu():
  Lv.Eval(Tw.X(e), n, vs, bs)

# a word that is not 0 comes from the left when the right is 0
def left(m: Mu(), +k: Mu(), +u: U32, -P: Data, +q: {k == Some{0} : Mu()}, e: {Maybe.bind(&2, U32, U32, m, +x => Maybe.bind(&2, U32, U32, k, y => Me.Bin.eval(Sh.Bin.or{}, x, y))) == Some{u} : Mu()}, +o: {U32.is_ne(u, 0) == True{} : Bool}, go: @+x: U32 -> @+a: {m == Some{x} : Mu()} -> @+b: {U32.is_ne(x, 0) == True{} : Bool} -> P) -> P:
  match m e:
    case None{} e:
      K.none.some(U32, P, u, e)
    case Some{+x} e:
      +h = {(%q : {Maybe.bind(&2, U32, U32, _, y => Me.Bin.eval(Sh.Bin.or{}, x, y)) == Some{u} : Mu()}; e) : {Some{U32.or(x, 0)} == Some{u} : Mu()}}
      +f = {Equal.trans(U32, x, U32.or(x, 0), u, Equal.sym(U32, U32.or(x, 0), x, Hf.u32.or.zero(x)), K.some.inj(U32, U32.or(x, 0), u, h)) : {x == u : U32}}
      go(x)({==})((%Equal.sym(U32, x, u, f) : {U32.is_ne(_, 0) == True{} : Bool}; o))

def no(+x: U32, h: {U32.is_ne(x, 0) == False{} : Bool}) -> {x == 0 : U32}:
  Q.eq.of(x, 0, Bl.not.f(U32.is_eq(x, 0), h))

def bare(+n: U32, +vs: Vs(), +bs: Mm.Buffers, h: Lq.Answer(G.Bare(), n, vs, bs, False{})) -> {Ev(G.Bare(), n, vs, bs) == Some{0} : Mu()}:
  match h:
    case Tuple{+x, Tuple{e, z}}:
      (%no(x, z) : {Ev(G.Bare(), n, vs, bs) == Some{_} : Mu()}; e)

def May.law(+n: U32, +vs: Vs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, x => Gc.And({Ev(Ma.Ne(G.V(G.Allowed()), G.K(0)), n, vs, bs) == Some{x} : Mu()}, {U32.is_ne(x, 0) == True{} : Bool}))

def may(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +z: {Ev(G.Bare(), n, vs, bs) == Some{0} : Mu()}, h: Lq.Answer(G.Soon(), n, vs, bs, True{})) -> May.law(n, vs, bs):
  match h:
    case Tuple{+u, Tuple{+e, +o}}:
      Kc.ands(Ev(Fc.ready(), n, vs, bs), Ev(Ma.And(Ma.Join(May(), G.Bare()), Rests()), n, vs, bs), u, May.law(n, vs, bs), e, o, _ => +y => _ => _ => +e2 => +o2 =>
        Kc.ands(Ev(Ma.Join(May(), G.Bare()), n, vs, bs), Ev(Rests(), n, vs, bs), y, May.law(n, vs, bs), e2, o2, +a => _ => +e3 => +o3 => _ => _ =>
          left(Ev(May(), n, vs, bs), Ev(G.Bare(), n, vs, bs), a, May.law(n, vs, bs), z, e3, o3, +c => +e4 => +o4 =>
            Kc.ands(Ev(Ma.Ne(G.V(G.Allowed()), G.K(0)), n, vs, bs), Ev(Ma.Eq(G.V(G.Spec()), G.K(0)), n, vs, bs), c, May.law(n, vs, bs), e4, o4, +x => _ => +e5 => +o5 => _ => _ => (x, (e5, o5))))))

def none(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +x: U32, +a: Tw.Is(vs, G.Allowed(), 0), e: {Ev(Ma.Ne(G.V(G.Allowed()), G.K(0)), n, vs, bs) == Some{x} : Mu()}) -> {Some{0} == Some{x} : Mu()}:
  (%a : {Maybe.bind(&2, U32, U32, _, +v => Me.Bin.eval(Sh.Bin.ne{}, v, 0)) == Some{x} : Mu()}; e)

def same.no(+x: U32, +f: {Some{0} == Some{x} : Mu()}, +o: {U32.is_ne(x, 0) == True{} : Bool}) -> Empty:
  K.ff(Empty, (%Equal.sym(U32, 0, x, K.some.inj(U32, 0, x, f)) : {U32.is_ne(_, 0) == True{} : Bool}; o))

def allowed(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +a: Tw.Is(vs, G.Allowed(), 0), h: May.law(n, vs, bs)) -> Empty:
  match h:
    case Tuple{+x, Tuple{+e, +o}}:
      same.no(x, none(n, vs, bs, x, a, e), o)

# The mode
# --------

def W2() -> Sh.Code:
  Ma.Let(G.Aside(), G.M(G.K(G.At.park())), Ma.Let(G.Piece(), Ma.Shift(Sh.Bin.shr{}, G.K(G.Helper.pages()), G.M(G.K(G.At.class()))), Ma.End()))

def W1() -> Sh.Code:
  Ma.Let(G.Mode(), G.M(G.K(G.At.mode())), W2())

def Told(+vs: Vs(), +bs: Mm.Buffers) -> Data:
  Na.First(G.Mode(), Tw.X(G.M(G.K(G.At.mode()))), G.Group.slice(W2()), 0, vs, bs)

def told(+vs: Vs(), +bs: Mm.Buffers, +rm: Lt.Room(vs), h: Tw.Stays(G.Group.slice(L.Words.code(0n)), 0, vs, bs)) -> Told(vs, bs):
  +e = {Tw.X(G.M(G.K(G.At.parity()))) : Sh.Exp}
  Na.first(G.Mode(), Tw.X(G.M(G.K(G.At.mode()))), G.Group.slice(W2()), 0, vs, bs, {==}, Lt.there(vs, G.Mode(), rm, {==}),
    Ef.any(G.Bank(), e, G.Group.slice(W1()), 0, vs, bs, Na.first(G.Bank(), e, G.Group.slice(W1()), 0, vs, bs, {==}, Lt.there(vs, G.Bank(), rm, {==}), h)))

def read(+two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, p: En.Placed(0n, two, b, vs)) -> {Ev(G.M(G.K(G.At.mode())), 0, vs, bs) == S.Link(bs, two, G.At.mode()) : Mu()}:
  match p:
    case Tuple{+hb, Tuple{+hr, _}}:
      %Equal.sym(U32, U32.add(Gr.U(Sl.Slice.links(two)), G.At.mode()), Gr.U(Nat.add(Sl.Slice.links(two), 49n)), Equal.sym(U32, Gr.U(Nat.add(Sl.Slice.links(two), 49n)), U32.add(Gr.U(Sl.Slice.links(two)), G.At.mode()), Gr.nat(Sl.Slice.links(two), 49n))) : {Ev(G.M(G.K(G.At.mode())), 0, vs, bs) == Me.Read(bs, 0, _) : Mu()}
      Equal.cong(Mu(), Mu(), m => Maybe.bind(&2, U32, U32, m, a => Me.Read(bs, 0, a)), Ev(Ma.Add(G.V(G.Base()), Ma.Add(G.V(G.Rel()), G.K(G.At.mode()))), 0, vs, bs), Some{Gr.U(Nat.add(Sl.Slice.links(two), 49n))}, Pf.link.at(0, two, 0n, 49n, vs, bs, hb, hr, G.K(G.At.mode()), {==}))

def mode(+two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +p: En.Placed(0n, two, b, vs), +m: Tw.Is(vs, G.Mode(), G.Mode.many()), h: Told(vs, bs)) -> S.Link.is(bs, two, G.At.mode(), G.Mode.many()):
  match h:
    case Tuple{+x, Tuple{+e, Tuple{+a, _}}}:
      +q = {K.some.inj(U32, x, G.Mode.many(), Equal.trans(Mu(), Some{x}, Me.At(U32, vs, G.Mode(), 0), Some{G.Mode.many()}, Equal.sym(Mu(), Me.At(U32, vs, G.Mode(), 0), Some{x}, a), m)) : {x == G.Mode.many() : U32}}
      %q : S.Link.is(bs, two, G.At.mode(), _)
      Equal.trans(Mu(), S.Link(bs, two, G.At.mode()), Ev(G.M(G.K(G.At.mode())), 0, vs, bs), Some{x}, Equal.sym(Mu(), Ev(G.M(G.K(G.At.mode())), 0, vs, bs), S.Link(bs, two, G.At.mode()), read(two, b, vs, bs, p)), e)

def either(+two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +p: En.Placed(0n, two, b, vs), +t: Told(vs, bs), +a: May.law(0, vs, bs), h: Gc.Alt(Tw.Is(vs, G.Allowed(), 0), Tw.Is(vs, G.Mode(), G.Mode.many()))) -> S.Link.is(bs, two, G.At.mode(), G.Mode.many()):
  match h:
    case Inl{z}:
      Empty.absurd(S.Link.is(bs, two, G.At.mode(), G.Mode.many()), allowed(0, vs, bs, z, a))
    case Inr{m}:
      mode(two, b, vs, bs, p, m, t)

# LEMMA
def many(+two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +rm: Lt.Room(vs), +p: En.Placed(0n, two, b, vs), +wo: Tw.Stays(G.Group.slice(L.Words.code(0n)), 0, vs, bs), wa: L.Wants(0n, two, Me.St{vs, bs}), ak: Ak.Asks(0, vs, bs)) -> S.Link.is(bs, two, G.At.mode(), G.Mode.many()):
  match wa ak:
    case Tuple{w, _} Tuple{_, Tuple{_, Tuple{so, ba}}}:
      either(two, b, vs, bs, p, told(vs, bs, rm, wo), may(0, vs, bs, bare(0, vs, bs, ba), so), w)
