# A lane with no entry gives no value to an offer
# ===============================================
#
# The phase of the last entry is 0 when there is no entry (L.Phase.code), and a turn of the kind joins has the phase 1. So the first lane on its way back to a call is in no such turn. LEMMA odd: Odd.law(joins) of ./lanes_behind_law.bend, from the same for the way through the collector (Gathers.law).

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/lets.bend as Le
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_ground.bend as Bg
import ./lanes_behind_firm.bend as Fm
import ./lanes_behind_law.bend as Bl2
import ./lanes_inside_before.bend as Bf
import ./lanes_inside_law.bend as I
import ./lanes_inside_links.bend as Il
import ./lanes_inside_phase.bend as Ip
import ./lanes_inside_step.bend as St
import ./lanes_kinds.bend as Kd
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_saves_on.bend as So
import ./lanes_start_saved.bend as Ns
import ./lanes_state.bend as S
import ./lanes_stay_kind.bend as Sk
import ./lanes_steps.bend as T
import ./lanes_turn_last.bend as Tl
import ./lanes_value_deed.bend as Vd

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

# The phase
# ---------

def zero.bit(b: Bool) -> {Me.Bin.eval(Sh.Bin.and{}, Me.Bit(U32.is_ne(0, 0)), Me.Bit(b)) == Some{0} : Mu()}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def zero.and(+f: U32) -> {Me.Bin.eval(Sh.Bin.and{}, Me.Bit(U32.is_ne(0, 0)), Me.Bit(U32.is_eq(0, f))) == Some{0} : Mu()}:
  zero.bit(U32.is_eq(0, f))

def all.zero(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +f: U32, +he: S.Vars.has(vs, G.Ent(), 0), +hf: S.Vars.has(vs, G.Fc(), f)) -> {Ip.Eval(Ip.All(), n, vs, bs) == Some{0} : Mu()}:
  Ko.two(Sh.Bin.and{}, Ma.Ne(G.V(G.Ent()), G.K(0)), Ma.Eq(G.V(G.Ent()), G.V(G.Fc())), n, vs, bs, Me.Bit(U32.is_ne(0, 0)), Me.Bit(U32.is_eq(0, f)), 0, Ko.two(Sh.Bin.ne{}, G.V(G.Ent()), G.K(0), n, vs, bs, 0, 0, Me.Bit(U32.is_ne(0, 0)), he, {==}, {==}), Ko.two(Sh.Bin.eq{}, G.V(G.Ent()), G.V(G.Fc()), n, vs, bs, 0, f, Me.Bit(U32.is_eq(0, f)), he, hf, {==}), zero.and(f))

def phase.of(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +a: {Ip.Eval(Ip.All(), n, vs, bs) == Some{0} : Mu()}, k: Ip.Knew(n, vs, bs)) -> {T.D(vs, G.Phase()) == 0 : U32}:
  match k:
    case Tuple{+x, Tuple{+q, Tuple{+w, Tuple{Tuple{+e, +p}, Tuple{+hq, +hw}}}}}:
      +b = {(%Equal.sym(Mu(), Ip.Eval(Il.Phase.exp(), n, vs, bs), Some{q}, hq) : {Maybe.bind(&2, U32, U32, _, j => Me.Read(bs, 0, j)) == Some{w} : Mu()}; hw) : {Ip.Eval(Ip.Word.exp(), n, vs, bs) == Some{w} : Mu()}}
      +z = {K.some.inj(U32, x, 0, Equal.trans(Mu(), Some{x}, Ip.Eval(Ip.Exp(), n, vs, bs), Some{0}, Equal.sym(Mu(), Ip.Eval(Ip.Exp(), n, vs, bs), Some{x}, e), Ip.zero(n, vs, bs, w, a, b))) : {x == 0 : U32}}
      Equal.trans(U32, T.D(vs, G.Phase()), x, 0, Ns.known(vs, G.Phase(), x, p), z)

# LEMMA
def phase(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +l: Tl.Long(Me.St{vs, bs}), +e: {T.D(vs, G.Ent()) == 0 : U32}, +k: L.Stays(L.Phase.code(), n, Me.St{vs, bs})) -> {T.D(vs, G.Phase()) == 0 : U32}:
  +r = {T.room(vs, l) : Le.Room(vs)}
  phase.of(n, vs, bs, all.zero(n, vs, bs, T.D(vs, G.Fc()), (%e : S.Vars.has(vs, G.Ent(), _); T.held(vs, G.Ent(), r, {==})), T.held(vs, G.Fc(), r, {==})), Ip.knew(n, vs, bs, r, k))

# The kind
# --------

def no.join(-X: Type, +n: U32, +x: Me.St, +z: {T.D(C.St.vs(x), G.Phase()) == 0 : U32}, h: Vd.Deeds(5n, n, x)) -> X:
  match h:
    case Tuple{_, Tuple{_, Tuple{+p, _}}}:
      +e = {Equal.trans(U32, Vd.D(Kd.Fetched(n, x), G.Phase()), Vd.D(x, G.Phase()), 0, Vd.stay(L.Fetch.code(), n, x, G.Phase(), {==}), z) : {Vd.D(Kd.Fetched(n, x), G.Phase()) == 0 : U32}}
      K.ff(X, (%e : {U32.is_eq(_, 1) == True{} : Bool}; p))

# nothing is counted
def ent(+k: Nt.Wd, +c: Ss.Call, +two: Nat, +vs: Vs(), +v: Mm.Buffers, cs: S.Cells, +s: S.Space, +sz: So.Sized(two, v), h: N.Task.words(None{}, c, k, Nil{}, Nil{}, Nil{}, So.Out(two, vs, v), two, cs, s)) -> {T.D(vs, G.Ent()) == 0 : U32}:
  match cs h:
    case S.Cells{_, _, _, _} Tuple{_, Tuple{+a, _}}:
      K.some.inj(U32, T.D(vs, G.Ent()), 0, Equal.trans(Mu(), Some{T.D(vs, G.Ent())}, S.Link(So.Out(two, vs, v), two, 20), Some{0}, Equal.sym(Mu(), S.Link(So.Out(two, vs, v), two, 20), Some{T.D(vs, G.Ent())}, Ns.six.ent(two, vs, v, Ns.written(two, vs, v, sz))), a))

# The law
# -------

# LAW, open: Odd.law(q) for the way through the collector alone
def Gathers.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: St.Ts() -> @+ys: St.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+s: S.Space ->
    M.Right(I.Tn(h)) -> N.Means(I.Tn(h), a) -> I.Wide(h) -> L.Bounds(h) -> {L.Deed.of(L.Here.n(h), x) == q : L.Deed} -> Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s) ->
      Bf.Gathers(i, St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, cs, s, C.St.vs(x), Bg.V0(h, x)) -> Sk.Goes(h, x, u, a, Some{cs})

def knows(+h: L.Here, +x: Me.St, w: I.Works(h, x)) -> L.Stays(L.Phase.code(), L.Here.n(h), x):
  match w:
    case Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+p, _}}}}}}}}}, _}}}:
      p

def comes.at(-X: Type, +h: L.Here, x: Me.St, +u: Me.St, +c: Ss.Call, +k: Nt.Wd, +cs: S.Cells, +s: S.Space, +dq: {L.Deed.of(L.Here.n(h), x) == L.Deed.joins{} : L.Deed}, ln: Bg.Lane(h, x, u), tw: N.Task.words(None{}, c, k, Nil{}, Nil{}, Nil{}, So.Out(N.Prog.two(St.Prog(I.Tn(h))), C.St.vs(x), Bg.V0(h, x)), N.Prog.two(St.Prog(I.Tn(h))), cs, s)) -> X:
  match x dq ln tw:
    case Me.St{+vs, +bs} +dq Tuple{Tuple{_, +len}, Tuple{Tuple{_, Tuple{Tuple{_, +sz}, _}}, Tuple{+wk, _}}} tw:
      no.join(X, L.Here.n(h), Me.St{vs, bs}, phase(L.Here.n(h), vs, bs, len, ent(k, c, N.Prog.two(St.Prog(I.Tn(h))), vs, Bg.V0(h, Me.St{vs, bs}), cs, s, sz, tw), knows(h, Me.St{vs, bs}, wk)), Vd.joins(L.Here.n(h), Me.St{vs, bs}, len, dq))

def lane.of(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, gr: Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s)) -> Bg.Lane(h, x, u):
  match gr:
    case Tuple{Tuple{_, +ln}, _}:
      ln

def comes(-X: Type, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +dq: {L.Deed.of(L.Here.n(h), x) == L.Deed.joins{} : L.Deed}, ln: Bg.Lane(h, x, u), o: Bf.Comes(i, St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, cs, s, C.St.vs(x), Bg.V0(h, x))) -> X:
  match o:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, +tw}}}}}}}}:
      comes.at(X, h, x, u, c, k, cs, s, dq, ln, tw)

def odd.of(g: Gathers.law(L.Deed.joins{}), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, ri: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +bd: I.Wide(h), bo: L.Bounds(h), +dq: {L.Deed.of(L.Here.n(h), x) == L.Deed.joins{} : L.Deed}, +gr: Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s),
  o: Gc.Alt(Bf.Comes(i, St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, cs, s, C.St.vs(x), Bg.V0(h, x)), Bf.Gathers(i, St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, cs, s, C.St.vs(x), Bg.V0(h, x)))) -> Sk.Goes(h, x, u, a, Some{cs}):
  match o:
    case Inl{+f}:
      comes(Sk.Goes(h, x, u, a, Some{cs}), h, x, u, a, i, cs, xs, ys, own, c, es, s, dq, lane.of(h, x, u, a, i, cs, xs, ys, own, c, es, s, gr), f)
    case Inr{+f}:
      g(h, x, u, a, i, cs, xs, ys, own, c, es, s, ri, me, bd, bo, dq, gr, f)

# LEMMA
def odd(g: Gathers.law(L.Deed.joins{})) -> Bl2.Odd.law(L.Deed.joins{}):
  h => x => u => a => i => cs => xs => ys => own => c => es => s => ri => me => bd => bo => dq => gr => o => odd.of(g, h, x, u, a, i, cs, xs, ys, own, c, es, s, ri, me, bd, bo, K.p2.fst({L.Deed.of(L.Here.n(h), x) == L.Deed.joins{} : L.Deed}, {Fm.Firm(L.Here.n(h), x) == True{} : Bool}, dq), gr, o)
