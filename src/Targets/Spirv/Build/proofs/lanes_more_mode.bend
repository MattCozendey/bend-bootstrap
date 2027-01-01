# A lane that shows its frames does so in the mode many
# =====================================================
#
#   many   LEMMA. The first lane offers calls only with pieces (Wants of ./lanes_lane.bend), and a lane from 1 on has work only with pieces

import Base
import Base
import ./lanes_shows_asked.bend as Ak
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Machine/group.bend as G
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_goes_runs.bend as Gs
import ./lanes_joins_opens_on.bend as Hjo
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/proofs/known_control.bend as Kc
import ./lanes_lane_quiet.bend as Lq
import ../../Machine/proofs/lets.bend as Lt
import ./lanes_lane.bend as Lx
import ../../Machine/impl.bend as Ma
import ../../Shader/proofs/meaning.bend as Me
import ../../Model/shared/memory.bend as Mm
import ./lanes_more_end.bend as Mnd
import ./lanes_more_soon.bend as Mso
import ./lanes_now.bend as N
import ./lanes_next_call.bend as Nc
import ./lanes_state.bend as S
import ../../Shader/impl.bend as Shd
import ./lanes_shows_many.bend as Sma
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ./lanes_steps.bend as T
import ./lanes_all.bend as Tl

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def unlike(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +rv: Lt.Room(vs), +x: U32, +z: {T.D(vs, G.Allowed()) == 0 : U32}, +e: {Mso.Ev(Ma.Ne(G.V(G.Allowed()), G.K(0)), n, vs, bs) == Some{x} : Mu()}, +o: {U32.is_ne(x, 0) == True{} : Bool}) -> Empty:
  +f = {(%T.held(vs, G.Allowed(), rv, {==}) : {Maybe.bind(&2, U32, U32, _, +a => Me.Bin.eval(Shd.Bin.ne{}, a, 0)) == Some{x} : Mu()}; e) : {Some{Me.Bit(U32.is_ne(T.D(vs, G.Allowed()), 0))} == Some{x} : Mu()}}
  +b = {Mso.bit(U32.is_ne(T.D(vs, G.Allowed()), 0), x, K.some.inj(U32, Me.Bit(U32.is_ne(T.D(vs, G.Allowed()), 0)), x, f), o) : {U32.is_ne(T.D(vs, G.Allowed()), 0) == True{} : Bool}}
  K.ff(Empty, (%z : {U32.is_ne(_, 0) == True{} : Bool}; b))

def allowed(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +rv: Lt.Room(vs), +d: {T.D(vs, G.Allowed()) == 0 : U32}, +z: {Mso.Ev(G.Bare(), n, vs, bs) == Some{0} : Mu()}, h: Lq.Answer(G.Soon(), n, vs, bs, True{})) -> Empty:
  match h:
    case Tuple{+u, Tuple{+e, +o}}:
      Kc.ands(Mso.Ev(Sma.Fc.ready(), n, vs, bs), Mso.Ev(Ma.And(Ma.Join(Sma.May(), G.Bare()), Sma.Rests()), n, vs, bs), u, Empty, e, o, +x1 => +y => +e1 => +o1 => +e2 => +o2 =>
        Kc.ands(Mso.Ev(Ma.Join(Sma.May(), G.Bare()), n, vs, bs), Mso.Ev(Sma.Rests(), n, vs, bs), y, Empty, e2, o2, +a => +r => +e4 => +o4 => +e5 => +o5 =>
          Sma.left(Mso.Ev(Sma.May(), n, vs, bs), Mso.Ev(G.Bare(), n, vs, bs), a, Empty, z, e4, o4, +c => +e7 => +o7 =>
            Kc.ands(Mso.Ev(Ma.Ne(G.V(G.Allowed()), G.K(0)), n, vs, bs), Mso.Ev(Ma.Eq(G.V(G.Spec()), G.K(0)), n, vs, bs), c, Empty, e7, o7, +x3 => +x4 => +e3 => +o3 => +e8 => +o8 =>
              unlike(n, vs, bs, rv, x3, d, e3, o3)))))

def no.more(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +rv: Lt.Room(vs), +d: {T.D(vs, G.Allowed()) == 0 : U32}, h: Ak.Asks(n, vs, bs)) -> Empty:
  match h:
    case Tuple{_, Tuple{_, Tuple{so, ba}}}:
      allowed(n, vs, bs, rv, d, Sma.bare(n, vs, bs, ba), so)

def May(+vs: Vs()) -> Data:
  Gc.Alt(S.Vars.has(vs, G.Allowed(), 0), S.Vars.has(vs, G.Mode(), G.Mode.many()))

def may(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +rv: Lt.Room(vs), +h: Ak.Asks(n, vs, bs), a: May(vs)) -> S.Vars.has(vs, G.Mode(), G.Mode.many()):
  match a:
    case Inl{+z}:
      Empty.absurd(S.Vars.has(vs, G.Mode(), G.Mode.many()), no.more(n, vs, bs, rv, K.some.inj(U32, T.D(vs, G.Allowed()), 0, Equal.trans(Mu(), Some{T.D(vs, G.Allowed())}, Me.At(U32, vs, G.Allowed(), 0), Some{0}, Equal.sym(Mu(), Me.At(U32, vs, G.Allowed(), 0), Some{T.D(vs, G.Allowed())}, T.held(vs, G.Allowed(), rv, {==})), z)), h))
    case Inr{m}:
      m

# what the first lane knows of its mode
def First(l: Nat, +two: Nat, +vs: Vs(), +w: Mm.Buffers) -> Data:
  match l:
    case 0n:
      Gc.And(Mnd.Moded(0n, two, vs, w), May(vs))
    case 1n+_:
      Unit

def one(+a: Mu(), +x: U32, +y: U32, +e: {a == Some{x} : Mu()}, +f: {a == Some{y} : Mu()}) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Mu(), Some{x}, a, Some{y}, Equal.sym(Mu(), a, Some{x}, e), f))

def link(+n: U32, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +m: U32, +rv: Lt.Room(vs), +h: Ak.Asks(n, vs, bs), f: First(0n, two, vs, w), +vw: S.View.of(u, 0n, two, w), +li: S.Link.is(u, two, G.At.mode(), m)) -> {m == G.Mode.many() : U32}:
  ((+x, (+ix, +lx)), +a) = f
  +mm = {may(n, vs, bs, rv, h, a) : S.Vars.has(vs, G.Mode(), G.Mode.many())}
  +e1 = {one(Me.At(U32, vs, G.Mode(), 0), x, G.Mode.many(), ix, mm) : {x == G.Mode.many() : U32}}
  +e2 = {one(S.Link(u, two, G.At.mode()), m, x, li, Equal.trans(Mu(), S.Link(u, two, G.At.mode()), S.Link(w, two, G.At.mode()), Some{x}, Equal.sym(Mu(), S.Link(w, two, G.At.mode()), S.Link(u, two, G.At.mode()), Gs.seen(w, u, two, G.At.mode(), {==}, vw)), lx)) : {m == x : U32}}
  Equal.trans(U32, m, x, G.Mode.many(), e2, e1)

def helper(+j: Nat, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +own: Maybe<&2, S.Own>, +c: Ssp.Call, +es: List<&2, S.Entry>, +u: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +l: Nat, +m: U32, h: N.Mode.now(u, two, r, e, Tl.Tasks.at(xs, Nc.Runs(1n+j, own, c, es), ys), l, m)) -> {m == G.Mode.many() : U32}:
  match h:
    case Inl{q}:
      q
    case Inr{Tuple{Tuple{a, +b}, _}}:
      Hjo.not.one(j, xs, own, c, es, ys, {m == G.Mode.many() : U32}, a, b)

def either(l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +m: U32, +r: U32, +e: U32, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +own: Maybe<&2, S.Own>, +c: Ssp.Call, +es: List<&2, S.Entry>, +rv: Lt.Room(vs), +h: Ak.Asks(Gr.U(l), vs, bs), f: First(l, two, vs, w), +vw: S.View.of(u, l, two, w), +li: S.Link.is(u, two, G.At.mode(), m), mo: N.Mode.now(u, two, r, e, Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys), l, m)) -> {m == G.Mode.many() : U32}:
  match l f mo:
    case 0n f _:
      link(Gr.U(0n), two, vs, bs, w, u, m, rv, h, f, vw, li)
    case 1n++j _ mo:
      helper(j, xs, ys, own, c, es, u, two, r, e, 1n+j, m, mo)

# LEMMA
def many(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ssp.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +own: Maybe<&2, S.Own>, +c: Ssp.Call, +es: List<&2, S.Entry>, +sd: List<&2, S.Said>, +ck: Maybe<&2, Ssp.Call>, +cs: S.Cells, +u: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c0: U32, +vs: Vs(), +bs: Mm.Buffers, +w: Mm.Buffers, +rv: Lt.Room(vs), +h: Ak.Asks(Gr.U(l), vs, bs), f: First(l, N.Prog.two(g), vs, w), +vw: S.View.of(u, l, N.Prog.two(g), w),
  b: Lx.Body.far(i, N.Turn{g, q, s, r, e, wd}, l, S.All{Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys), sd, ck}, cs, u, m, p, k, c0)) -> {m == G.Mode.many() : U32}:
  match b:
    case Tuple{_, Tuple{_, Tuple{Tuple{mo, _}, Tuple{_, Tuple{_, Tuple{li, _}}}}}}:
      either(l, N.Prog.two(g), vs, bs, w, u, m, r, e, xs, ys, own, c, es, rv, h, f, vw, li, mo)
