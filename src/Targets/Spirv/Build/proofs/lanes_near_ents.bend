# How many entries the first lane has before a turn
# =================================================
#
# LEMMA ents: on each of its three ways (Way of ./lanes_inside_clause.bend) the lane has at most 24 entries, and with more than 8 neither a phase nor a call beside (Ents of ./lanes_near_law.bend). LEMMA offers: it offers at most 8.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Gm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lane_cells.bend as Lc
import ./lanes_behind_empty.bend as Be
import ./lanes_inside_before.bend as Bf
import ./lanes_inside_clause.bend as Cl
import ./lanes_inside_phase.bend as Ip
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as L
import ./lanes_more_count.bend as Mc
import ./lanes_near_law.bend as Nl
import ./lanes_now.bend as N
import ./lanes_own_state.bend as Ow
import ./lanes_saves_on.bend as So
import ./lanes_sees.bend as Se
import ./lanes_start_saved.bend as Ns
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_turn_last.bend as Tl

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

# What the words of the slice say
# -------------------------------

# x: the number of the entries
def Count(+x: U32, +j: U32) -> Data:
  Gc.And(Gc.Le(U32.to_nat(x), 24n), Gc.Alt(Gc.Le(U32.to_nat(x), 8n), {j == 0 : U32}))

def link(+two: Nat, +v: Mm.Buffers, +k: U32, +x: U32, +y: U32, a: S.Link.is(v, two, k, x), b: S.Link.is(v, two, k, y)) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Mu(), Some{x}, S.Link(v, two, k), Some{y}, Equal.sym(Mu(), S.Link(v, two, k), Some{x}, a), b))

def small(+k: Nat, +h: Gc.Le(k, 24n)) -> Gc.Le(U32.to_nat(Gr.U(k)), 24n):
  %Equal.sym(Nat, U32.to_nat(Gr.U(k)), k, Pc.to.u(k, Mc.fits(k, h))) : Gc.Le(_, 24n)
  h

def joined(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +c: Ss.Call, +own: Bool, +fs: List<&2, S.Frames()>, +six: Ns.Six(two, vs, v), +fc: Gc.Le(U32.to_nat(So.Fc.on(two, vs, v)), 8n), h: N.Join.now(So.Out(two, vs, v), two, c, own, fs)) -> Gc.Alt(Gc.Le(U32.to_nat(T.D(vs, G.Ent())), 8n), {T.D(vs, G.Join()) == 0 : U32}):
  match h:
    case Inl{Tuple{_, Tuple{Tuple{+x, Tuple{+a, Tuple{+b, _}}}, _}}}:
      +e = {Equal.trans(U32, So.Fc.on(two, vs, v), x, T.D(vs, G.Ent()), link(two, So.Out(two, vs, v), 44, So.Fc.on(two, vs, v), x, Ns.six.fc(two, vs, v, six), b), link(two, So.Out(two, vs, v), 20, x, T.D(vs, G.Ent()), a, Ns.six.ent(two, vs, v, six))) : {So.Fc.on(two, vs, v) == T.D(vs, G.Ent()) : U32}}
      Inl{(%e : Gc.Le(U32.to_nat(_), 8n); fc)}
    case Inr{Tuple{+a, _}}:
      Inr{link(two, So.Out(two, vs, v), 21, T.D(vs, G.Join()), 0, Ns.six.join(two, vs, v, six), a)}

# n: what the lane has noted since the call is counted too
def words(+own: Maybe<&2, S.Own>, +c: Ss.Call, +w: Nt.Wd, +es: Es(), +xs: List<&2, S.Noted>, +ys: N.Halfs(), +two: Nat, +vs: Vs(), +v: Mm.Buffers, cs: S.Cells, +s: S.Space, +sz: So.Sized(two, v), +fc: Gc.Le(U32.to_nat(So.Fc.on(two, vs, v)), 8n), +n: Gc.Le(Nat.add(N.Task.count(own, es, xs), List.length(&2, N.Half, ys)), 24n), h: N.Task.words(own, c, w, es, xs, ys, So.Out(two, vs, v), two, cs, s)) -> Count(T.D(vs, G.Ent()), T.D(vs, G.Join())):
  match cs h:
    case S.Cells{_, _, _, _} Tuple{_, Tuple{+a, Tuple{_, Tuple{_, Tuple{Tuple{+j, _}, _}}}}}:
      +six = Ns.written(two, vs, v, sz)
      +k = {Nat.add(N.Task.count(own, es, xs), List.length(&2, N.Half, ys)) : Nat}
      ((%(link(two, So.Out(two, vs, v), 20, Gr.U(k), T.D(vs, G.Ent()), a, Ns.six.ent(two, vs, v, six)) : {Gr.U(k) == T.D(vs, G.Ent()) : U32}) : Gc.Le(U32.to_nat(_), 24n); small(k, n)),
        joined(two, vs, v, c, S.Call.is_own(own, c), S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(es, S.Watched.noted(xs))), six, fc, j))

# a collection notes nothing
def still(+own: Maybe<&2, S.Own>, +es: Es(), +xs: List<&2, S.Noted>, +m: List<&2, Nt.Wd>, +s: S.Space, h: N.Room.now(m, s, N.Task.count(own, es, xs))) -> Gc.Le(Nat.add(N.Task.count(own, es, xs), 0n), 24n):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, +l}}}}:
      %Equal.sym(Nat, Nat.add(N.Task.count(own, es, xs), 0n), N.Task.count(own, es, xs), K.add.zero(N.Task.count(own, es, xs))) : Gc.Le(_, 24n)
      l

def quiet(+own: Maybe<&2, S.Own>, +c: Ss.Call, +w: Nt.Wd, +es: Es(), +xs: List<&2, S.Noted>, +two: Nat, +vs: Vs(), +v: Mm.Buffers, cs: S.Cells, +s: S.Space, +sz: So.Sized(two, v), +fc: Gc.Le(U32.to_nat(So.Fc.on(two, vs, v)), 8n), +h: N.Task.words(own, c, w, es, xs, Nil{}, So.Out(two, vs, v), two, cs, s)) -> Count(T.D(vs, G.Ent()), T.D(vs, G.Join())):
  match cs h:
    case S.Cells{+m, +sh, +a1, +a2} Tuple{+b0, Tuple{+b1, Tuple{+b2, Tuple{+b3, Tuple{+b4, Tuple{+r, +b5}}}}}}:
      words(own, c, w, es, xs, Nil{}, two, vs, v, S.Cells{m, sh, a1, a2}, s, sz, fc, still(own, es, xs, m, s, r), (b0, (b1, (b2, (b3, (b4, (r, b5)))))))

def goes(+i: N.Far, g: N.Prog, l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space, +vs: Vs(), +v: Mm.Buffers, +sz: So.Sized(N.Prog.two(g), v), +fc: Gc.Le(U32.to_nat(So.Fc.on(N.Prog.two(g), vs, v)), 8n), h: N.Lane.goes.far(Some{i}, g, l, own, c, es, cs, s, So.Out(N.Prog.two(g), vs, v))) -> Count(T.D(vs, G.Ent()), T.D(vs, G.Join())):
  match g l sz fc h:
    case N.Prog{_, _, _, _, +two, _} 0n +sz +fc Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+m, Tuple{+ks, Tuple{_, Tuple{_, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+xs, Tuple{+ys, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, +n}, Tuple{_, a}}}}}}}}}}}}}}}}}}}}}:
      words(own, c, k, es, xs, ys, two, vs, v, Se.Cells.seen(cs, m, ks), s, sz, fc, n, a)
    case N.Prog{_, _, _, _, +two, _} 1n+_ +sz +fc Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+m, Tuple{+ks, Tuple{_, Tuple{_, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+xs, Tuple{+ys, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, +n}, Tuple{_, a}}}}}}}}}}}}}}}}}}}}:
      words(own, c, k, es, xs, ys, two, vs, v, Se.Cells.seen(cs, m, ks), s, sz, fc, n, a)

def comes(+i: N.Far, g: N.Prog, l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space, +vs: Vs(), +v: Mm.Buffers, +sz: So.Sized(N.Prog.two(g), v), +fc: Gc.Le(U32.to_nat(So.Fc.on(N.Prog.two(g), vs, v)), 8n), h: N.Lane.comes.far(Some{i}, g, l, own, c, es, cs, s, So.Out(N.Prog.two(g), vs, v))) -> Count(T.D(vs, G.Ent()), T.D(vs, G.Join())):
  match g l sz fc h:
    case N.Prog{_, _, _, _, +two, _} 0n +sz +fc Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, Tuple{_, a}}}}}}}}}:
      quiet(None{}, c, k, Nil{}, Nil{}, two, vs, v, cs, s, sz, fc, a)
    case N.Prog{_, _, _, _, +two, _} 1n+_ +sz +fc Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, a}}}}}}}}:
      quiet(None{}, c, k, Nil{}, Nil{}, two, vs, v, cs, s, sz, fc, a)

def gathers(+i: N.Far, g: N.Prog, l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space, +vs: Vs(), +v: Mm.Buffers, +sz: So.Sized(N.Prog.two(g), v), +fc: Gc.Le(U32.to_nat(So.Fc.on(N.Prog.two(g), vs, v)), 8n), h: N.Lane.gathers.far(Some{i}, g, l, own, c, es, cs, s, So.Out(N.Prog.two(g), vs, v))) -> Count(T.D(vs, G.Ent()), T.D(vs, G.Join())):
  match g l sz fc h:
    case N.Prog{_, _, _, _, +two, _} 0n +sz +fc Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+m, Tuple{+ks, Tuple{_, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+xs, Tuple{_, Tuple{_, a}}}}}}}}}}}}}}}}}}}:
      quiet(None{}, c, k, es, xs, two, vs, v, Se.Cells.seen(cs, m, ks), s, sz, fc, a)
    case N.Prog{_, _, _, _, +two, _} 1n++n +sz +fc Tuple{Tuple{+no, _}, _}:
      Lc.no.zero(Count(T.D(vs, G.Ent()), T.D(vs, G.Join())), n, no)

def way(+i: N.Far, +g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space, +vs: Vs(), +v: Mm.Buffers, +sz: So.Sized(N.Prog.two(g), v), +fc: Gc.Le(U32.to_nat(So.Fc.on(N.Prog.two(g), vs, v)), 8n), h: Cl.Way(i, g, l, own, c, es, cs, s, So.Out(N.Prog.two(g), vs, v))) -> Count(T.D(vs, G.Ent()), T.D(vs, G.Join())):
  match h:
    case Inl{a}:
      goes(i, g, l, own, c, es, cs, s, vs, v, sz, fc, a)
    case Inr{Inl{a}}:
      comes(i, g, l, own, c, es, cs, s, vs, v, sz, fc, a)
    case Inr{Inr{a}}:
      gathers(i, g, l, own, c, es, cs, s, vs, v, sz, fc, a)

# The phase of the last entry
# ---------------------------

def never.bit(b: Bool) -> {Me.Bin.eval(Sh.Bin.and{}, Me.Bit(b), Me.Bit(False{})) == Some{0} : Mu()}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def never.and(+e: U32, +f: U32, +ne: {U32.is_eq(e, f) == False{} : Bool}) -> {Me.Bin.eval(Sh.Bin.and{}, Me.Bit(U32.is_ne(e, 0)), Me.Bit(U32.is_eq(e, f))) == Some{0} : Mu()}:
  %Equal.sym(Bool, U32.is_eq(e, f), False{}, ne) : {Me.Bin.eval(Sh.Bin.and{}, Me.Bit(U32.is_ne(e, 0)), Me.Bit(_)) == Some{0} : Mu()}
  never.bit(U32.is_ne(e, 0))

def never(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +e: U32, +f: U32, +ne: {U32.is_eq(e, f) == False{} : Bool}, +he: S.Vars.has(vs, G.Ent(), e), +hf: S.Vars.has(vs, G.Fc(), f)) -> {Ip.Eval(Ip.All(), n, vs, bs) == Some{0} : Mu()}:
  Ko.two(Sh.Bin.and{}, Ma.Ne(G.V(G.Ent()), G.K(0)), Ma.Eq(G.V(G.Ent()), G.V(G.Fc())), n, vs, bs, Me.Bit(U32.is_ne(e, 0)), Me.Bit(U32.is_eq(e, f)), 0, Ko.two(Sh.Bin.ne{}, G.V(G.Ent()), G.K(0), n, vs, bs, e, 0, Me.Bit(U32.is_ne(e, 0)), he, {==}, {==}), Ko.two(Sh.Bin.eq{}, G.V(G.Ent()), G.V(G.Fc()), n, vs, bs, e, f, Me.Bit(U32.is_eq(e, f)), he, hf, {==}), never.and(e, f, ne))

def differ(b: Bool, +x: U32, +y: U32, +e: {U32.is_eq(x, y) == b : Bool}, +hx: Gc.Le(9n, U32.to_nat(x)), +hy: Gc.Le(U32.to_nat(y), 8n)) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, K.le.trans(9n, U32.to_nat(x), 8n, hx, (%Equal.sym(U32, x, y, Q.eq.of(x, y, e)) : Gc.Le(U32.to_nat(_), 8n); hy)))
    case False{}:
      {==}

def phase(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +r: Le.Room(vs), +he: Gc.Le(9n, U32.to_nat(T.D(vs, G.Ent()))), +hf: Gc.Le(U32.to_nat(T.D(vs, G.Fc())), 8n), +k: L.Stays(L.Phase.code(), n, Me.St{vs, bs})) -> {T.D(vs, G.Phase()) == 0 : U32}:
  Be.phase.of(n, vs, bs, never(n, vs, bs, T.D(vs, G.Ent()), T.D(vs, G.Fc()), differ(U32.is_eq(T.D(vs, G.Ent()), T.D(vs, G.Fc())), T.D(vs, G.Ent()), T.D(vs, G.Fc()), {==}, he, hf), T.held(vs, G.Ent(), r, {==}), T.held(vs, G.Fc(), r, {==})), Ip.knew(n, vs, bs, r, k))

# Together
# --------

def low(+vs: Vs(), +i: U32, +r: Le.Room(vs), +ok: Le.Yes(Le.Ok(i)), +h: Gc.Le(U32.to_nat(T.D(vs, i)), 8n)) -> Nl.Low(vs, i):
  (T.D(vs, i), (T.held(vs, i, r, ok), h))

def zero(+vs: Vs(), +i: U32, +r: Le.Room(vs), +ok: Le.Yes(Le.Ok(i)), +e: {T.D(vs, i) == 0 : U32}) -> S.Vars.has(vs, i, 0):
  %e : S.Vars.has(vs, i, _)
  T.held(vs, i, r, ok)

def many(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +r: Le.Room(vs), +hf: Gc.Le(U32.to_nat(T.D(vs, G.Fc())), 8n), +k: L.Stays(L.Phase.code(), n, Me.St{vs, bs}), a: Gc.Alt(Gc.Le(U32.to_nat(T.D(vs, G.Ent())), 8n), {T.D(vs, G.Join()) == 0 : U32}), b: Gc.Alt(Gc.Le(U32.to_nat(T.D(vs, G.Ent())), 8n), Gc.Le(9n, U32.to_nat(T.D(vs, G.Ent()))))) -> Gc.Alt(Nl.Low(vs, G.Ent()), Gc.And(S.Vars.has(vs, G.Phase(), 0), S.Vars.has(vs, G.Join(), 0))):
  match a b:
    case Inl{+h} _:
      Inl{low(vs, G.Ent(), r, {==}, h)}
    case Inr{_} Inl{+h}:
      Inl{low(vs, G.Ent(), r, {==}, h)}
    case Inr{+j} Inr{+h}:
      Inr{(zero(vs, G.Phase(), r, {==}, phase(n, vs, bs, r, h, hf, k)), zero(vs, G.Join(), r, {==}, j))}

# LEMMA
def ents(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +r: Le.Room(vs), +hf: Gc.Le(U32.to_nat(T.D(vs, G.Fc())), 8n), +k: L.Stays(L.Phase.code(), n, Me.St{vs, bs}), h: Count(T.D(vs, G.Ent()), T.D(vs, G.Join()))) -> K.P2(Nl.Ents(vs), Nl.Low(vs, G.Fc())):
  match h:
    case Tuple{+a, +b}:
      (((T.D(vs, G.Ent()), (T.held(vs, G.Ent(), r, {==}), a)), many(n, vs, bs, r, hf, k, b, Gm.le.or(U32.to_nat(T.D(vs, G.Ent())), 8n))), low(vs, G.Fc(), r, {==}, hf))

# LEMMA. A lane on its way
def on.way(+i: N.Far, +g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +r: Le.Room(vs), +sz: So.Sized(N.Prog.two(g), v), +k: L.Stays(L.Phase.code(), n, Me.St{vs, bs}), +h: Cl.Way(i, g, l, own, c, es, cs, s, So.Out(N.Prog.two(g), vs, v))) -> K.P2(Nl.Ents(vs), Nl.Low(vs, G.Fc())):
  ents(n, vs, bs, r, Bf.few(i, g, l, own, c, es, cs, s, vs, v, sz, h), k, way(i, g, l, own, c, es, cs, s, vs, v, sz, Bf.few.count(N.Prog.two(g), vs, v, sz, S.Own.count(own), es, K.p2.fst(N.Entries.count(So.Out(N.Prog.two(g), vs, v), N.Prog.two(g), S.Own.count(own), es), S.Own.at(own, So.Out(N.Prog.two(g), vs, v), N.Prog.two(g)), Ow.either.words(Some{i}, g, l, own, c, es, cs, s, So.Out(N.Prog.two(g), vs, v), h))), h))
