# The lane after Top
# ==================
#
# Top of ../../Machine/group.bend, as the task of the lane: when the variable of the number of entries says c, the count in the memory, the last frame and its phase come to say it too.
# b: where the watched frames of the lane start; k: what the variable of the number of offers says before; k1: how many offers there are now.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/refs.bend as Rf
import ../../Link/proofs/exp.bend as Ex
import ../../Code/impl.bend as Cd
import ../../tuning.bend as Tune
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_holds.bend as H
import ./lanes_apart.bend as A
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_watch.bend as Wa
import ./lanes_frame.bend as Fr
import ./lanes_pop.bend as Po
import ./lanes_told.bend as Td
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_note_run.bend as Nr
import ./lanes_top.bend as Tp
import ./lanes_now.bend as Nw
import ../../Link/proofs/ins_step.bend as In
import ../../Link/proofs/grow.bend as Gw
import ./lanes_topped.bend as Td2
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_note_law.bend as Nl

# The last entry in the slice
# ---------------------------

def Phased(+v: Mm.Buffers, +two: Nat, +i: Nat) -> Data:
  Hp.Ex(U32, f => S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(i))), f))

def word.first(+i: Nat) -> {U32.inc(Gr.U(Nat.add(64n, Nat.double(i)))) == Gr.U(Nat.add(65n, Nat.double(Nat.add(i, 0n)))) : U32}:
  %Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)) : {U32.inc(Gr.U(Nat.add(64n, Nat.double(i)))) == Gr.U(Nat.add(65n, Nat.double(_))) : U32}
  %Oi.u32.inc_eq(Gr.U(Nat.add(64n, Nat.double(i)))) : {_ == Gr.U(Nat.add(65n, Nat.double(i))) : U32}
  Gr.eq([i], [], Gr.G.a{Gr.G.n{Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.v{0n}}}}, Gr.G.k{1}}, Gr.G.n{Li.E.a{Li.E.k{65n}, Li.E.d{Li.E.v{0n}}}}, {==})

def word.next(+i: Nat) -> {U32.add(Gr.U(Nat.add(64n, Nat.double(i))), 2) == Gr.U(Nat.add(64n, Nat.double(1n+i))) : U32}:
  Gr.eq([i], [], Gr.G.a{Gr.G.n{Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.v{0n}}}}, Gr.G.k{2}}, Gr.G.n{Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}}}, {==})

def phased.first(+v: Mm.Buffers, +two: Nat, +i: Nat, +f: U32, h: S.Link.is(v, two, U32.inc(Gr.U(Nat.add(64n, Nat.double(i)))), f)) -> Phased(v, two, Nat.add(i, 0n)):
  (f, (%word.first(i) : S.Link.is(v, two, _, f); h))

# the offer number j after the first i has a phase
def offered(es: List<&2, S.Entry>, j: Nat, +v: Mm.Buffers, +two: Nat, +i: Nat, h: S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(i)))), e: {List.length(&2, S.Entry, es) == 1n+j : Nat}) -> Phased(v, two, Nat.add(i, j)):
  match es j h e:
    case Nil{} j0 _ e0:
      K.zero.succ(Phased(v, two, Nat.add(i, j0)), j0, e0)
    case Con{S.Entry.closed{_, _}, _} 0n Tuple{Tuple{_, x}, _} _:
      phased.first(v, two, i, 4, x)
    case Con{S.Entry{_, _, +p, _}, _} 0n Tuple{Tuple{_, x}, _} _:
      phased.first(v, two, i, S.Phase.number(p), x)
    case Con{S.Entry.closed{_, _}, +rest} 1n+(+q) Tuple{_, more} e0:
      %Equal.sym(Nat, Nat.add(i, 1n+q), 1n+Nat.add(i, q), K.add.succ(i, q)) : Phased(v, two, _)
      offered(rest, q, v, two, 1n+i, (%word.next(i) : S.Offers.at(rest, v, two, _); more), K.succ.inj(List.length(&2, S.Entry, rest), 1n+q, e0))
    case Con{S.Entry{_, _, _, _}, +rest} 1n+(+q) Tuple{_, more} e0:
      %Equal.sym(Nat, Nat.add(i, 1n+q), 1n+Nat.add(i, q), K.add.succ(i, q)) : Phased(v, two, _)
      offered(rest, q, v, two, 1n+i, (%word.next(i) : S.Offers.at(rest, v, two, _); more), K.succ.inj(List.length(&2, S.Entry, rest), 1n+q, e0))

# LEMMA: the last one of them, the own work or an offer, has a phase
def phase(own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, p: Nat, +v: Mm.Buffers, +two: Nat, a: S.Own.at(own, v, two), h: S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))), e: {J.Offered(own, es) == 1n+p : Nat}) -> Phased(v, two, p):
  match own p a h e:
    case None{} p0 _ h0 e0:
      offered(es, p0, v, two, 0n, h0, e0)
    case Some{S.Own{_, _, _}} 0n Tuple{_, Tuple{x, _}} _ _:
      (3, x)
    case Some{S.Own{_, _, _}} 1n+(+q) _ h0 e0:
      offered(es, q, v, two, 1n, h0, K.succ.inj(List.length(&2, S.Entry, es), 1n+q, e0))

# what the last one of c entries is, when k1 of them are offers
def Ends(c: Nat, +k1: Nat, +v: Mm.Buffers, +two: Nat) -> Data:
  match c:
    case 0n:
      Unit
    case 1n+(+p):
      Gc.Alt(Gc.And({Nat.is_eq(1n+p, k1) == True{} : Bool}, Phased(v, two, p)), {Nat.is_eq(1n+p, k1) == False{} : Bool})

def ends.if(q: Bool, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +p: Nat, +k1: Nat, +v: Mm.Buffers, +two: Nat, +l1: Gc.Le(k1, J.Offered(own, es)), +l2: Gc.Le(J.Offered(own, es), 1n+p), a: S.Own.at(own, v, two), h: S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))), +e: {Nat.is_eq(1n+p, k1) == q : Bool}) -> Ends(1n+p, k1, v, two):
  match q:
    case True{}:
      Inl{(e, phase(own, es, p, v, two, a, h, Li.le.eq(J.Offered(own, es), 1n+p, l2, (%Equal.sym(Nat, 1n+p, k1, K.eq.nat(1n+p, k1, e)) : Gc.Le(_, J.Offered(own, es)); l1))))}
    case False{}:
      Inr{e}

def ends(c: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +k1: Nat, +v: Mm.Buffers, +two: Nat, +l1: Gc.Le(k1, J.Offered(own, es)), +l2: Gc.Le(J.Offered(own, es), c), a: S.Own.at(own, v, two), h: S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own)))))) -> Ends(c, k1, v, two):
  match c l2:
    case 0n _:
      Unit{}
    case 1n+(+p) +l:
      ends.if(Nat.is_eq(1n+p, k1), own, es, p, k1, v, two, l1, l, a, h, {==})

def app.len(xs: List<&2, S.Entry>, +ys: List<&2, S.Entry>) -> Gc.Le(List.length(&2, S.Entry, xs), List.length(&2, S.Entry, List.append(&2, S.Entry, xs, ys))):
  match xs:
    case Nil{}:
      K.le.of_zero(List.length(&2, S.Entry, ys))
    case Con{_, +rest}:
      app.len(rest, ys)

# not more than all offers
def split.le(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +k: Nat, h: J.Split(own, es, k)) -> Gc.Le(k, J.Offered(own, es)):
  (+ds, (+os, (+e, (_, (_, +f))))) = h
  %Equal.sym(Nat, k, Nat.add(S.Own.count(own), List.length(&2, S.Entry, ds)), f) : Gc.Le(_, J.Offered(own, es))
  %Equal.sym(List<&2, S.Entry>, es, List.append(&2, S.Entry, ds, os), e) : Gc.Le(Nat.add(S.Own.count(own), List.length(&2, S.Entry, ds)), J.Offered(own, _))
  Li.le([S.Own.count(own), List.length(&2, S.Entry, ds), List.length(&2, S.Entry, List.append(&2, S.Entry, ds, os))], [Li.Two{Li.E.v{1n}, Li.E.v{2n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, (app.len(ds, os), Unit{}), {==})

# Numbers
# -------

# the place of the phase of the last one of 1 + p entries, as Top finds it
def place(+p: Nat) -> {U32.add(63, U32.shln(Gr.U(1n+p), 1n)) == Gr.U(Nat.add(65n, Nat.double(p))) : U32}:
  %Tp.shl1.is(Gr.U(1n+p)) : {U32.add(63, _) == Gr.U(Nat.add(65n, Nat.double(p))) : U32}
  %Equal.sym(U32, O.Left(Gr.U(1n+p), 1n), Gr.U(Nat.double(1n+p)), Fn.left(1n, 1n+p)) : {U32.add(63, _) == Gr.U(Nat.add(65n, Nat.double(p))) : U32}
  Gr.eq([p], [], Gr.G.a{Gr.G.k{63}, Gr.G.n{Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}}}, Gr.G.n{Li.E.a{Li.E.k{65n}, Li.E.d{Li.E.v{0n}}}}, {==})

def one.less(+p: Nat) -> {U32.sub(Gr.U(1n+p), 1) == Gr.U(p) : U32}:
  Gr.eq([p], [], Gr.G.s{Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Gr.G.k{1}}, Gr.G.n{Li.E.v{0n}}, {==})

# the last word of the room of the watched frames
def late(+b: Nat) -> {U32.sub(Ls.At(Nat.add(960n, b)), 2) == Ls.At(Td2.Late(b)) : U32}:
  %Equal.sym(U32, Ls.At(Nat.add(960n, b)), Gr.U(Nat.double(Nat.add(960n, b))), Ls.at.u(Nat.add(960n, b))) : {U32.sub(_, 2) == Ls.At(Td2.Late(b)) : U32}
  %Equal.sym(U32, Ls.At(Td2.Late(b)), Gr.U(Nat.double(Td2.Late(b))), Ls.at.u(Td2.Late(b))) : {U32.sub(Gr.U(Nat.double(Nat.add(960n, b))), 2) == _ : U32}
  Gr.eq([b], [], Gr.G.s{Gr.G.n{Li.E.d{Li.E.a{Li.E.k{960n}, Li.E.v{0n}}}}, Gr.G.k{2}}, Gr.G.n{Li.E.d{Li.E.a{Li.E.k{959n}, Li.E.v{0n}}}}, {==})

def ne.zero(+p: Nat, +hc: Gc.Le(1n+p, 25n)) -> {U32.is_ne(Gr.U(1n+p), 0) == True{} : Bool}:
  Equal.cong(Bool, Bool, x => Bool.not(x), U32.is_eq(Gr.U(1n+p), Gr.U(0n)), False{}, Fn.eq(1n+p, 0n, Nl.few(1n+p, hc), {==}))

# either a noted fork went, or an offer
def Went(+c: Nat, +k: Nat, +k1: Nat) -> Data:
  Gc.Alt(Gc.And({k1 == k : Nat}, Gc.Le(k, c)), Gc.And({k == 1n+c : Nat}, {k1 == c : Nat}))

def min(+c: Nat, +k: Nat, +k1: Nat, +hc: Gc.Le(1n+c, 25n), h: Went(c, k, k1)) -> {Tp.Min(Gr.U(c), Gr.U(k)) == Gr.U(k1) : U32}:
  match h:
    case Inl{Tuple{+e, +l}}:
      %Equal.sym(Nat, k1, k, e) : {Tp.Min(Gr.U(c), Gr.U(k)) == Gr.U(_) : U32}
      %Equal.sym(Bool, U32.is_lt(Gr.U(c), Gr.U(k)), False{}, Fn.lt.no(c, k, Nl.few(c, Wa.before(c, 25n, hc)), Nl.few(k, K.le.trans(k, c, 25n, l, Wa.before(c, 25n, hc))), l)) : {Me.Pick(Me.Bit(_), Gr.U(c), Gr.U(k)) == Gr.U(k) : U32}
      {==}
    case Inr{Tuple{+e, +f}}:
      %Equal.sym(Nat, k1, c, f) : {Tp.Min(Gr.U(c), Gr.U(k)) == Gr.U(_) : U32}
      %Equal.sym(Nat, k, 1n+c, e) : {Tp.Min(Gr.U(c), Gr.U(_)) == Gr.U(c) : U32}
      %Equal.sym(Bool, U32.is_lt(Gr.U(c), Gr.U(1n+c)), True{}, Equal.trans(Bool, U32.is_lt(Gr.U(c), Gr.U(1n+c)), Nat.is_lt(c, 1n+c), True{}, Fn.lt(c, 1n+c, Nl.few(c, Wa.before(c, 25n, hc)), Nl.few(1n+c, hc)), K.le.lt(c, 1n+c, K.le.refl(1n+c)))) : {Me.Pick(Me.Bit(_), Gr.U(c), Gr.U(1n+c)) == Gr.U(c) : U32}
      {==}

def few1(+c: Nat, +k: Nat, +k1: Nat, +hc: Gc.Le(1n+c, 25n), h: Went(c, k, k1)) -> Gc.Le(k1, 25n):
  match h:
    case Inl{Tuple{+e, +l}}:
      %Equal.sym(Nat, k1, k, e) : Gc.Le(_, 25n)
      K.le.trans(k, c, 25n, l, Wa.before(c, 25n, hc))
    case Inr{Tuple{_, +f}}:
      %Equal.sym(Nat, k1, c, f) : Gc.Le(_, 25n)
      Wa.before(c, 25n, hc)

def same(+c: Nat, +k: Nat, +k1: Nat, +q: Bool, +hc: Gc.Le(1n+c, 25n), +h: Went(c, k, k1), e: {Nat.is_eq(c, k1) == q : Bool}) -> {U32.is_eq(Gr.U(c), Tp.Min(Gr.U(c), Gr.U(k))) == q : Bool}:
  %Equal.sym(U32, Tp.Min(Gr.U(c), Gr.U(k)), Gr.U(k1), min(c, k, k1, hc, h)) : {U32.is_eq(Gr.U(c), _) == q : Bool}
  Equal.trans(Bool, U32.is_eq(Gr.U(c), Gr.U(k1)), Nat.is_eq(c, k1), q, Fn.eq(c, k1, Nl.few(c, Wa.before(c, 25n, hc)), Nl.few(k1, few1(c, k, k1, hc, h))), e)

# The variable of all offers
# --------------------------

# there is one entry more, or a noted one less: the number stays
def ripe.more(+c1: Nat, +o: Nat, +c: Nat, +x: Nat, +d: U32, +hc: Gc.Le(1n+c1, 25n), +lc: Gc.Le(c, c1), +lo: Gc.Le(o, c), +e: {d == Gr.U(x) : U32}, h: J.Ripe.is(o, c, x)) -> Gc.And({Tp.Min(Gr.U(c1), d) == Gr.U(x) : U32}, J.Ripe.is(o, c1, x)):
  match h:
    case Inl{+a}:
      ((%Equal.sym(U32, d, Gr.U(x), e) : {Tp.Min(Gr.U(c1), _) == Gr.U(x) : U32}; min(c1, x, x, hc, Inl{({==}, (%Equal.sym(Nat, x, o, a) : Gc.Le(_, c1); K.le.trans(o, c, c1, lo, lc)))})), Inl{a})
    case Inr{Tuple{+a, Tuple{+l, +g}}}:
      ((%Equal.sym(U32, d, Gr.U(x), e) : {Tp.Min(Gr.U(c1), _) == Gr.U(x) : U32}; min(c1, x, x, hc, Inl{({==}, K.le.trans(x, c, c1, g, lc))})), Inr{(a, (l, K.le.trans(x, c, c1, g, lc)))})

# there is one entry less
def Fewer(+o: Nat, +c1: Nat, +d: U32) -> Data:
  Hp.Ex(Nat, x => Gc.And({Tp.Min(Gr.U(c1), d) == Gr.U(x) : U32}, J.Ripe.is(o, c1, x)))

def ripe.min(+c1: Nat, +x: Nat, +y: Nat, +d: U32, +hc: Gc.Le(1n+c1, 25n), +e: {d == Gr.U(x) : U32}, h: Went(c1, x, y)) -> {Tp.Min(Gr.U(c1), d) == Gr.U(y) : U32}:
  %Equal.sym(U32, d, Gr.U(x), e) : {Tp.Min(Gr.U(c1), _) == Gr.U(y) : U32}
  min(c1, x, y, hc, h)

def ripe.fork.if(+c1: Nat, +x: Nat, +d: U32, +hc: Gc.Le(1n+c1, 25n), +lo: Gc.Le(8n, c1), +e: {d == Gr.U(x) : U32}, +l: Gc.Le(8n, x), +g: Gc.Le(x, 1n+c1), o: Gc.Alt(Gc.Le(x, c1), Gc.Le(1n+c1, x))) -> Fewer(8n, c1, d):
  match o:
    case Inl{+w}:
      (x, (ripe.min(c1, x, x, d, hc, e, Inl{({==}, w)}), Inr{({==}, (l, w))}))
    case Inr{+w}:
      (c1, (ripe.min(c1, x, c1, d, hc, e, Inr{(Li.le.eq(x, 1n+c1, g, w), {==})}), Inr{({==}, (lo, K.le.refl(c1)))}))

# a noted one
def ripe.fork(+c1: Nat, +o: Nat, +x: Nat, +d: U32, +hc: Gc.Le(1n+c1, 25n), +lo: Gc.Le(o, c1), +e: {d == Gr.U(x) : U32}, h: J.Ripe.is(o, 1n+c1, x)) -> Fewer(o, c1, d):
  match h:
    case Inl{+a}:
      (x, (ripe.min(c1, x, x, d, hc, e, Inl{({==}, (%Equal.sym(Nat, x, o, a) : Gc.Le(_, c1); lo))}), Inl{a}))
    case Inr{Tuple{+a, Tuple{+l, +g}}}:
      %Equal.sym(Nat, o, 8n, a) : Fewer(_, c1, d)
      ripe.fork.if(c1, x, d, hc, (%a : Gc.Le(_, c1); lo), e, l, g, M.le.or(x, c1))

def ripe.all(+c: Nat, +x: Nat, h: J.Ripe.is(c, c, x)) -> {x == c : Nat}:
  match h:
    case Inl{+a}:
      a
    case Inr{Tuple{+a, Tuple{+l, +g}}}:
      Li.le.eq(x, c, g, (%Equal.sym(Nat, c, 8n, a) : Gc.Le(_, x); l))

# an offer
def ripe.offer(+c1: Nat, +x: Nat, +d: U32, +hc: Gc.Le(1n+c1, 25n), +e: {d == Gr.U(x) : U32}, h: J.Ripe.is(1n+c1, 1n+c1, x)) -> Fewer(c1, c1, d):
  (c1, (ripe.min(c1, x, c1, d, hc, e, Inr{(ripe.all(1n+c1, x, h), {==})}), Inl{{==}}))

# the word that a variable is
def held.is(+vs: List<&2, U32>, +i: U32, +x: U32, h: S.Vars.has(vs, i, x)) -> {T.D(vs, i) == x : U32}:
  Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Me.At(U32, vs, i, 0), Some{x}, h)

# a variable that was not set
def def.same(+us: Le.Sets(), +vs: List<&2, U32>, +i: U32, +room: Le.Room(vs), +ok: Le.Yes(Le.Sets.ok(us)), e: {Le.Look(us, vs, i) == Me.At(U32, vs, i, 0) : Maybe<&2, U32>}) -> {T.D(Le.Puts(us, vs), i) == T.D(vs, i) : U32}:
  Equal.cong(Maybe<&2, U32>, U32, x => Maybe.default(&2, U32, x, 0), Me.At(U32, Le.Puts(us, vs), i, 0), Me.At(U32, vs, i, 0), Equal.trans(Maybe<&2, U32>, Me.At(U32, Le.Puts(us, vs), i, 0), Le.Look(us, vs, i), Me.At(U32, vs, i, 0), Le.look(us, vs, i, room, ok), e))

# The run
# -------

def Known(+vs: List<&2, U32>, +c: Nat, +k: Nat, +rl: U32) -> Le.Sets():
  Tp.Known(Gr.U(c), Gr.U(k), T.D(vs, G.Me()), T.D(vs, G.Mode()), T.D(vs, G.Aged()), T.D(vs, G.Ripe()), T.D(vs, G.Spec()), T.D(vs, G.Ready()), rl)

def known(+vs: List<&2, U32>, +c: Nat, +k: Nat, +rl: U32, +r: Le.Room(vs), he: S.Vars.has(vs, G.Ent(), Gr.U(c)), hk: S.Vars.has(vs, G.Fc(), Gr.U(k)), hl: S.Vars.has(vs, G.Rel(), rl)) -> {Le.Puts(Known(vs, c, k, rl), vs) == vs : List<&2, U32>}:
  Le.selfs(Known(vs, c, k, rl), vs, (he, (hk, (T.held(vs, G.Me(), r, {==}), (T.held(vs, G.Mode(), r, {==}), (T.held(vs, G.Aged(), r, {==}), (T.held(vs, G.Ripe(), r, {==}), (T.held(vs, G.Spec(), r, {==}), (T.held(vs, G.Ready(), r, {==}), (hl, Unit{}))))))))))

def Spec(+vs: List<&2, U32>, +c: Nat, +k: Nat, +rl: U32, +v: Mm.Buffers) -> U32:
  Tp.Spec(Gr.U(c), Gr.U(k), T.D(vs, G.Me()), T.D(vs, G.Mode()), T.D(vs, G.Aged()), T.D(vs, G.Ripe()), T.D(vs, G.Spec()), T.D(vs, G.Ready()), rl, vs, v)

def Sets(+vs: List<&2, U32>, +c: Nat, +k: Nat, +rl: U32, +v: Mm.Buffers) -> Le.Sets():
  Tp.Sets7(Gr.U(c), Gr.U(k), T.D(vs, G.Aged()), T.D(vs, G.Ripe()), T.D(vs, G.Ready()), Spec(vs, c, k, rl, v), Nil{})

# how many words a collection may keep
def Keep(+vs: List<&2, U32>) -> Nat:
  Td2.Keep(Td2.Alone(T.D(vs, G.Me()), T.D(vs, G.Mode())))

# as Td2.Cs, with the numbers as Top has them
def Cs(+vs: List<&2, U32>, +b: Nat, +c: Nat) -> St.Stores():
  Tp.Wrote(Gr.U(c), Tp.Cap(T.D(vs, G.Me()), T.D(vs, G.Mode())), Ls.At(b), Ls.At(Td2.Late(b)))

def cs(+vs: List<&2, U32>, +b: Nat, +c: Nat) -> {Cs(vs, b, c) == Td2.Cs(b, c, Keep(vs)) : St.Stores()}:
  %Equal.sym(U32, Tp.Cap(T.D(vs, G.Me()), T.D(vs, G.Mode())), U32.from_nat(Keep(vs)), Td2.cap(T.D(vs, G.Me()), T.D(vs, G.Mode()))) : {Tp.Wrote(Gr.U(c), _, Ls.At(b), Ls.At(Td2.Late(b))) == Td2.Cs(b, c, Keep(vs)) : St.Stores()}
  %N.u32.from(c) : {Tp.Wrote(_, U32.from_nat(Keep(vs)), Ls.At(b), Ls.At(Td2.Late(b))) == Td2.Cs(b, c, Keep(vs)) : St.Stores()}
  {==}

# what the run of Top comes to: the variables us are set, and the last frame is there
def Run(+vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +s: S.Space, +c: Nat, +k1: Nat, +ds: St.Stores()) -> Data:
  Hp.Ex(Le.Sets(), us => Gc.And(J.Runs(G.Top(), vs, v, Le.Puts(us, vs), St.After(ds, v)), Gc.And(Le.Yes(Le.Sets.ok(us)), Gc.And(Le.Yes(Le.Sets.of(us, J.Top.vars())),
    Gc.And(S.Vars.has(Le.Puts(us, vs), G.Fc(), Gr.U(k1)), Gc.And(S.Vars.has(Le.Puts(us, vs), G.Ripe(), Tp.Min(Gr.U(c), T.D(vs, G.Ripe()))), J.Last(c, k1, Le.Puts(us, vs), St.After(ds, v), two, s)))))))

def long(+b: Nat, +q: Nat, h: Nl.Long(b, q)) -> Td2.Long(b, q):
  K.le.trans(960n+b, 2n+Nat.add(b, 958n), Q.times2(13n, q), Li.le([b], [], Li.E.a{Li.E.k{960n}, Li.E.v{0n}}, Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.k{958n}}}, Unit{}, {==}), h)

# the frame of the entry p, behind the two writes
def seen(+vs: List<&2, U32>, +v: Mm.Buffers, +b: Nat, +c: Nat, +p: Nat, +q: Nat, +w: U32, +fq: Wa.Fits16(q), +le: Nl.Long(b, q), +hp: Gc.Le(1n+p, 24n), h: {Me.Read(v, 1, Ls.At(Nl.Spot(b, p))) == Some{w} : Maybe<&2, U32>}) -> {St.Get(Cs(vs, b, c), v, 1, Ls.At(Nl.Spot(b, p))) == Some{w} : Maybe<&2, U32>}:
  +fp = Wa.fits31(Nl.Spot(b, p), q, fq, Wa.before(Nl.Spot(b, p), Q.times2(13n, q), Nl.long.spot(b, p, q, hp, le)))
  +fb = Wa.fits31(b, q, fq, Wa.before(b, Q.times2(13n, q), Nl.long.low(b, q, le)))
  +fl = Wa.fits31(Td2.Late(b), q, fq, Wa.before(Td2.Late(b), Q.times2(13n, q), long(b, q, le)))
  +x = Tp.Cap(T.D(vs, G.Me()), T.D(vs, G.Mode()))
  +n2 = {Q.eq.sym(Ls.At(Nl.Spot(b, p)), Ls.At(Td2.Late(b)), False{}, Nl.places(Nl.Spot(b, p), Td2.Late(b), fp, fl, Li.le([b, p], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{24n}}], Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{959n}, Li.E.v{0n}}, (hp, Unit{}), {==}))) : {U32.is_eq(Ls.At(Td2.Late(b)), Ls.At(Nl.Spot(b, p))) == False{} : Bool}}
  +n1 = Nl.places(b, Nl.Spot(b, p), fb, fp, Li.le([b, p], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==}))
  %Equal.sym(Bool, U32.is_eq(Ls.At(Td2.Late(b)), Ls.At(Nl.Spot(b, p))), False{}, n2) : {Bool.pick(Maybe<&2, U32>, Bool.and(True{}, _), Some{x}, St.Get(Tp.One(Gr.U(c), Ls.At(b)), v, 1, Ls.At(Nl.Spot(b, p)))) == Some{w} : Maybe<&2, U32>}
  %Equal.sym(Bool, U32.is_eq(Ls.At(b), Ls.At(Nl.Spot(b, p))), False{}, n1) : {Bool.pick(Maybe<&2, U32>, Bool.and(True{}, _), Some{Gr.U(c)}, Me.Read(v, 1, Ls.At(Nl.Spot(b, p)))) == Some{w} : Maybe<&2, U32>}
  h

# the last frame w is that of an offer, in the phase f
def ended.offer(+p: Nat, +k: Nat, +k1: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +two: Nat, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +q: Nat, +room: Le.Room(vs), +hc: Gc.Le(2n+p, 25n), +hk: Went(1n+p, k, k1), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q),
  +he: S.Vars.has(vs, G.Ent(), Gr.U(1n+p)), +hf: S.Vars.has(vs, G.Fc(), Gr.U(k)), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +w: U32, +hw: {Me.Read(v, 1, Ls.At(Nl.Spot(b, p))) == Some{w} : Maybe<&2, U32>}, +e: {Nat.is_eq(1n+p, k1) == True{} : Bool}, +f: U32, +hl: S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(p))), f)) ->
  Run(vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}, 1n+p, k1, Cs(vs, b, 1n+p)):
  +rl = Gr.U(Sl.Slice.links(two))
  +us = {Con{Le.Known{G.Watch(), w}, Sets(vs, 1n+p, k, rl, v)} : Le.Sets()}
  +i1 = Td2.slot(v, b, q, fq, pg, Nl.long.low(b, q, le))
  +i2 = Td2.slot(v, Td2.Late(b), q, fq, pg, long(b, q, le))
  +ds = {Cs(vs, b, 1n+p) : St.Stores()}
  +t = {(i2, (i1, Unit{})) : St.There(ds, v)}
  +g = seen(vs, v, b, 1n+p, p, q, w, fq, le, hc, hw)
  +rd = {Equal.trans(Maybe<&2, U32>, Me.Read(St.After(ds, v), 1, Ls.At(Nl.Spot(b, p))), St.Get(ds, v, 1, Ls.At(Nl.Spot(b, p))), Some{w}, St.get(ds, v, 1, Ls.At(Nl.Spot(b, p)), t), g) : {Me.Read(St.After(ds, v), 1, Ls.At(Nl.Spot(b, p))) == Some{w} : Maybe<&2, U32>}}
  +fc = {Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, Tp.Min(Gr.U(1n+p), Gr.U(k)), Gr.U(k1), min(1n+p, k, k1, hc, hk)) : {Some{Tp.Min(Gr.U(1n+p), Gr.U(k))} == Some{Gr.U(k1)} : Maybe<&2, U32>}}
  +u2 = {Con{Le.Known{G.Phase(), f}, us} : Le.Sets()}
  (u2, ((%known(vs, 1n+p, k, rl, room, he, hf, hr) : {Me.Code.run(G.Top(), 0, 0, 0, _, v) == Some{Me.St{Le.Puts(u2, _), St.After(ds, v)}} : R.End()};
      Tp.entry(Gr.U(1n+p), Gr.U(p), Gr.U(k), T.D(vs, G.Me()), T.D(vs, G.Mode()), T.D(vs, G.Aged()), T.D(vs, G.Ripe()), T.D(vs, G.Spec()), T.D(vs, G.Ready()), rl, vs, v, Cd.Low8(Nat.add(960n, b)), Ls.At(Nat.add(960n, b)), Ls.At(b), Ls.At(Td2.Late(b)), Ls.At(Nl.Spot(b, p)), w, f, room,
        Nl.base(n, v, start, lim, b, old, r, y, hsp), Nl.base.shr(b, q, fq, le), Nl.count(b), late(b), i1, i2, ne.zero(p, Wa.before(1n+p, 25n, hc)), one.less(p), Nl.root(b, p), g, same(1n+p, k, k1, True{}, hc, hk, e),
        (%Equal.sym(U32, U32.add(63, U32.shln(Gr.U(1n+p), 1n)), Gr.U(Nat.add(65n, Nat.double(p))), place(p)) : {Me.Read(v, 0, U32.add(rl, _)) == Some{f} : Maybe<&2, U32>}; hl))),
    ({==}, ({==}, (Le.knows(u2, vs, G.Fc(), Gr.U(k1), room, {==}, fc), (Le.knows(u2, vs, G.Ripe(), Tp.Min(Gr.U(1n+p), T.D(vs, G.Ripe())), room, {==}, {==}),
      (w, (rd, (Le.knows(u2, vs, G.Watch(), w, room, {==}, {==}), Inl{(e, (f, (Wa.link0(v, St.After(ds, v), Wa.same0(ds, v, t, {==}), two, Gr.U(Nat.add(65n, Nat.double(p))), f, hl), Le.knows(u2, vs, G.Phase(), f, room, {==}, {==}))))})))))))))

# it is noted
def ended.noted(+p: Nat, +k: Nat, +k1: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +two: Nat, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +q: Nat, +room: Le.Room(vs), +hc: Gc.Le(2n+p, 25n), +hk: Went(1n+p, k, k1), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q),
  +he: S.Vars.has(vs, G.Ent(), Gr.U(1n+p)), +hf: S.Vars.has(vs, G.Fc(), Gr.U(k)), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +w: U32, +hw: {Me.Read(v, 1, Ls.At(Nl.Spot(b, p))) == Some{w} : Maybe<&2, U32>}, +e: {Nat.is_eq(1n+p, k1) == False{} : Bool}) ->
  Run(vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}, 1n+p, k1, Cs(vs, b, 1n+p)):
  +rl = Gr.U(Sl.Slice.links(two))
  +us = {Con{Le.Known{G.Watch(), w}, Sets(vs, 1n+p, k, rl, v)} : Le.Sets()}
  +i1 = Td2.slot(v, b, q, fq, pg, Nl.long.low(b, q, le))
  +i2 = Td2.slot(v, Td2.Late(b), q, fq, pg, long(b, q, le))
  +ds = {Cs(vs, b, 1n+p) : St.Stores()}
  +t = {(i2, (i1, Unit{})) : St.There(ds, v)}
  +g = seen(vs, v, b, 1n+p, p, q, w, fq, le, hc, hw)
  +rd = {Equal.trans(Maybe<&2, U32>, Me.Read(St.After(ds, v), 1, Ls.At(Nl.Spot(b, p))), St.Get(ds, v, 1, Ls.At(Nl.Spot(b, p))), Some{w}, St.get(ds, v, 1, Ls.At(Nl.Spot(b, p)), t), g) : {Me.Read(St.After(ds, v), 1, Ls.At(Nl.Spot(b, p))) == Some{w} : Maybe<&2, U32>}}
  +fc = {Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, Tp.Min(Gr.U(1n+p), Gr.U(k)), Gr.U(k1), min(1n+p, k, k1, hc, hk)) : {Some{Tp.Min(Gr.U(1n+p), Gr.U(k))} == Some{Gr.U(k1)} : Maybe<&2, U32>}}
  (us, ((%known(vs, 1n+p, k, rl, room, he, hf, hr) : {Me.Code.run(G.Top(), 0, 0, 0, _, v) == Some{Me.St{Le.Puts(us, _), St.After(ds, v)}} : R.End()};
      Tp.noted(Gr.U(1n+p), Gr.U(p), Gr.U(k), T.D(vs, G.Me()), T.D(vs, G.Mode()), T.D(vs, G.Aged()), T.D(vs, G.Ripe()), T.D(vs, G.Spec()), T.D(vs, G.Ready()), rl, vs, v, Cd.Low8(Nat.add(960n, b)), Ls.At(Nat.add(960n, b)), Ls.At(b), Ls.At(Td2.Late(b)), Ls.At(Nl.Spot(b, p)), w, room,
        Nl.base(n, v, start, lim, b, old, r, y, hsp), Nl.base.shr(b, q, fq, le), Nl.count(b), late(b), i1, i2, ne.zero(p, Wa.before(1n+p, 25n, hc)), one.less(p), Nl.root(b, p), g, same(1n+p, k, k1, False{}, hc, hk, e))),
    ({==}, ({==}, (Le.knows(us, vs, G.Fc(), Gr.U(k1), room, {==}, fc), (Le.knows(us, vs, G.Ripe(), Tp.Min(Gr.U(1n+p), T.D(vs, G.Ripe())), room, {==}, {==}),
      (w, (rd, (Le.knows(us, vs, G.Watch(), w, room, {==}, {==}), Inr{(e, Le.knows(us, vs, G.Phase(), 0, room, {==}, {==}))})))))))))

def ended(+p: Nat, +k: Nat, +k1: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +two: Nat, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +q: Nat, +room: Le.Room(vs), +hc: Gc.Le(2n+p, 25n), +hk: Went(1n+p, k, k1), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q),
  +he: S.Vars.has(vs, G.Ent(), Gr.U(1n+p)), +hf: S.Vars.has(vs, G.Fc(), Gr.U(k)), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +w: U32, +hw: {Me.Read(v, 1, Ls.At(Nl.Spot(b, p))) == Some{w} : Maybe<&2, U32>}, ph: Ends(1n+p, k1, v, two)) ->
  Run(vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}, 1n+p, k1, Cs(vs, b, 1n+p)):
  match ph:
    case Inl{Tuple{+e, Tuple{+f, +hl}}}:
      ended.offer(p, k, k1, vs, v, n, two, start, lim, b, old, r, y, q, room, hc, hk, fq, pg, le, he, hf, hr, hsp, w, hw, e, f, hl)
    case Inr{+e}:
      ended.noted(p, k, k1, vs, v, n, two, start, lim, b, old, r, y, q, room, hc, hk, fq, pg, le, he, hf, hr, hsp, w, hw, e)

def frame(+p: Nat, +k: Nat, +k1: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +two: Nat, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +q: Nat, +room: Le.Room(vs), +hc: Gc.Le(2n+p, 25n), +hk: Went(1n+p, k, k1), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q),
  +he: S.Vars.has(vs, G.Ent(), Gr.U(1n+p)), +hf: S.Vars.has(vs, G.Fc(), Gr.U(k)), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), ph: Ends(1n+p, k1, v, two), h: Sigma<&2, &2, U32, x => {Me.Read(v, 1, Ls.At(Nl.Spot(b, p))) == Some{x} : Maybe<&2, U32>}>) ->
  Run(vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}, 1n+p, k1, Cs(vs, b, 1n+p)):
  (+w, +hw) = h
  ended(p, k, k1, vs, v, n, two, start, lim, b, old, r, y, q, room, hc, hk, fq, pg, le, he, hf, hr, hsp, w, hw, ph)

# LEMMA
def top(c: Nat, +k: Nat, +k1: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +two: Nat, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +q: Nat, +room: Le.Room(vs), +hc: Gc.Le(1n+c, 25n), +hk: Went(c, k, k1), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q),
  +he: S.Vars.has(vs, G.Ent(), Gr.U(c)), +hf: S.Vars.has(vs, G.Fc(), Gr.U(k)), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), ph: Ends(c, k1, v, two)) ->
  Run(vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}, c, k1, Cs(vs, b, c)):
  match c ph:
    case 0n _:
      +rl = Gr.U(Sl.Slice.links(two))
      +us = {Sets(vs, 0n, k, rl, v) : Le.Sets()}
      (us, ((%known(vs, 0n, k, rl, room, he, hf, hr) : {Me.Code.run(G.Top(), 0, 0, 0, _, v) == Some{Me.St{Le.Puts(us, _), St.After(Cs(vs, b, 0n), v)}} : R.End()};
          Tp.none(Gr.U(k), T.D(vs, G.Me()), T.D(vs, G.Mode()), T.D(vs, G.Aged()), T.D(vs, G.Ripe()), T.D(vs, G.Spec()), T.D(vs, G.Ready()), rl, vs, v, Cd.Low8(Nat.add(960n, b)), Ls.At(Nat.add(960n, b)), Ls.At(b), Ls.At(Td2.Late(b)), room,
            Nl.base(n, v, start, lim, b, old, r, y, hsp), Nl.base.shr(b, q, fq, le), Nl.count(b), late(b), Td2.slot(v, b, q, fq, pg, Nl.long.low(b, q, le)), Td2.slot(v, Td2.Late(b), q, fq, pg, long(b, q, le)))),
        ({==}, ({==}, (Le.knows(us, vs, G.Fc(), Gr.U(k1), room, {==}, Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, Tp.Min(0, Gr.U(k)), Gr.U(k1), min(0n, k, k1, hc, hk))), (Le.knows(us, vs, G.Ripe(), Tp.Min(Gr.U(0n), T.D(vs, G.Ripe())), room, {==}, {==}),
          (Le.knows(us, vs, G.Watch(), 4294967295, room, {==}, {==}), Le.knows(us, vs, G.Phase(), 0, room, {==}, {==}))))))))
    case 1n+(+p) x:
      frame(p, k, k1, vs, v, n, two, start, lim, b, old, r, y, q, room, hc, hk, fq, pg, le, he, hf, hr, hsp, x, Rf.read.in(v, 1, Ls.At(Nl.Spot(b, p)), Td2.slot(v, Nl.Spot(b, p), q, fq, pg, Nl.long.spot(b, p, q, hc, le))))

# The task
# --------

def misses(j: Nat, +b: Nat, +c: Nat, +x: Nat, +a: Nat, +lo: Gc.Le(1n+b, a), +hi: Gc.Le(Nat.add(j, a), 959n+b)) -> Wa.Misses(j, Td2.Puts(b, c, x), a):
  match j:
    case 0n:
      Unit{}
    case 1n+(+p):
      ((K.lt.ne(b, a, K.le.lt(b, a, lo)), (Wa.ne.above(a, Td2.Late(b), K.le.trans(1n+a, 1n+Nat.add(p, a), 959n+b, K.le.right(p, a), hi)), Unit{})),
        misses(p, b, c, x, 1n+a, Wa.before(1n+b, 1n+a, lo), (%Equal.sym(Nat, Nat.add(p, 1n+a), 1n+Nat.add(p, a), K.add.succ(p, a)) : Gc.Le(_, 959n+b); hi)))

def in.area(+start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +c: Nat, +x: Nat) -> S.Puts.in(Td2.Puts(b, c, x), Wa.Area(S.Space{start, lim, Nat.add(960n, b), old, r, y})):
  %Equal.sym(Nat, Nat.sub(b, 0n), b, Nl.sub.none(b)) : S.Puts.in(Td2.Puts(b, c, x), [Gc.Spot{_, S.Watch.words()}])
  (Inl{(K.le.refl(b), Li.le([b], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{960n}, Li.E.v{0n}}, Unit{}, {==}))}, (Inl{(K.le.right(959n, b), K.le.refl(960n+b))}, Unit{}))

def grows(+m: H.Mem(), +b: Nat, +c: Nat, +x: Nat, +hb: Gc.Le(64n, b)) -> Ah.Grows(m, Td2.Mem(m, b, c, x)):
  +two = {K.le.trans(2n, 64n, b, {==}, hb) : Gc.Le(2n, b)}
  Inl{Wa.get.other(Td2.Puts(b, c, x), m, Nt.Flat.at(), (Wa.ne.above(Nt.Flat.at(), b, two), (Wa.ne.above(Nt.Flat.at(), Td2.Late(b), K.le.trans(2n, b, Td2.Late(b), two, K.le.right(959n, b))), Unit{})))}

# the counts, as N.Room.now says them
def spot.count(+b: Nat) -> {Nat.sub(Nl.Spot(b, 0n), 1n) == b : Nat}:
  Equal.trans(Nat, Nat.sub(Nat.add(b, 0n), 0n), Nat.add(b, 0n), b, Nl.sub.none(Nat.add(b, 0n)), K.add.zero(b))

def spot.late(+b: Nat) -> {Nl.Spot(b, 958n) == Td2.Late(b) : Nat}:
  Li.eq([b], Nil{}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{958n}}}, Li.E.a{Li.E.k{959n}, Li.E.v{0n}}, Unit{}, {==}, {==})

def Counts(+m: H.Mem(), +b: Nat, +c: Nat) -> Data:
  Gc.And({Nt.Mem.get(m, b) == Nt.Wd.num{c} : Nt.Wd}, Hp.Ex(Nat, x => Gc.And({Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x} : Nt.Wd}, Gc.And(Gc.Le(x, 24n), Gc.Le(c, 24n)))))

def now(+m: H.Mem(), +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +c: Nat, h: Counts(m, b, c)) -> Nw.Room.now(m, S.Space{start, lim, Nat.add(960n, b), old, r, y}, c):
  %Equal.sym(Nat, Nat.sub(Nl.Spot(b, 0n), 1n), b, spot.count(b)) : Gc.And({Nt.Mem.get(m, _) == Nt.Wd.num{c} : Nt.Wd}, Hp.Ex(Nat, x => Gc.And({Nt.Mem.get(m, Nl.Spot(b, 958n)) == Nt.Wd.num{x} : Nt.Wd}, Gc.And(Gc.Le(x, 24n), Gc.Le(c, 24n)))))
  %Equal.sym(Nat, Nl.Spot(b, 958n), Td2.Late(b), spot.late(b)) : Gc.And({Nt.Mem.get(m, b) == Nt.Wd.num{c} : Nt.Wd}, Hp.Ex(Nat, x => Gc.And({Nt.Mem.get(m, _) == Nt.Wd.num{x} : Nt.Wd}, Gc.And(Gc.Le(x, 24n), Gc.Le(c, 24n)))))
  h

def counts(+m: H.Mem(), +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +c: Nat, h: Nw.Room.now(m, S.Space{start, lim, Nat.add(960n, b), old, r, y}, c)) -> Counts(m, b, c):
  %spot.count(b) : Gc.And({Nt.Mem.get(m, _) == Nt.Wd.num{c} : Nt.Wd}, Hp.Ex(Nat, x => Gc.And({Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x} : Nt.Wd}, Gc.And(Gc.Le(x, 24n), Gc.Le(c, 24n)))))
  %spot.late(b) : Gc.And({Nt.Mem.get(m, Nat.sub(Nl.Spot(b, 0n), 1n)) == Nt.Wd.num{c} : Nt.Wd}, Hp.Ex(Nat, x => Gc.And({Nt.Mem.get(m, _) == Nt.Wd.num{x} : Nt.Wd}, Gc.And(Gc.Le(x, 24n), Gc.Le(c, 24n)))))
  h

def Mem(+vs: List<&2, U32>, +m: H.Mem(), +b: Nat, +c: Nat) -> H.Mem():
  Td2.Mem(m, b, c, Keep(vs))

# the run of Top, and the task after it
def Tops(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay) -> Data:
  +c = J.Count(own, es, xs)
  +ds = {Cs(vs, b, c) : St.Stores()}
  +s = {S.Space{start, lim, Nat.add(960n, b), old, r, y} : S.Space}
  Hp.Ex(Le.Sets(), us => Gc.And(J.Runs(G.Top(), vs, v, Le.Puts(us, vs), St.After(ds, v)), Gc.And(Le.Yes(Le.Sets.ok(us)), Gc.And(Le.Yes(Le.Sets.of(us, J.Top.vars())),
    Gc.And(J.Tracks(own, es, xs, False{}, False{}, Le.Puts(us, vs), St.After(ds, v), n, ms, two, S.Cells{Mem(vs, m, b, c), shown, notes, ss}, s), Nw.Room.now(Mem(vs, m, b, c), s, c))))))

def stays(+us: Le.Sets(), +vs: List<&2, U32>, +i: U32, +x: U32, +room: Le.Room(vs), +ok: Le.Yes(Le.Sets.ok(us)), +of: Le.Yes(Le.Sets.of(us, J.Top.vars())), +no: {Bt.Numbers.has(J.Top.vars(), i) == False{} : Bool}, h: S.Vars.has(vs, i, x)) -> S.Vars.has(Le.Puts(us, vs), i, x):
  Le.knows(us, vs, i, x, room, ok, Equal.trans(Maybe<&2, U32>, Le.Look(us, vs, i), Me.At(U32, vs, i, 0), Some{x}, Le.look.but(us, J.Top.vars(), vs, i, of, no), h))

def tops.of(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +q: Nat, +c0: Nat, +x0: Nat, +k1: Nat, +x1: Nat, +room: Le.Room(vs), +hc: Gc.Le(1n+J.Count(own, es, xs), 25n), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +hb: Gc.Le(64n, b),
  +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +he: S.Vars.has(vs, G.Ent(), Gr.U(J.Count(own, es, xs))), +hj: S.Vars.has(vs, G.Join(), 0), +sp: J.Split(own, es, k1), +rx: {Tp.Min(Gr.U(J.Count(own, es, xs)), T.D(vs, G.Ripe())) == Gr.U(x1) : U32}, +ri: J.Ripe.is(J.Offered(own, es), J.Count(own, es, xs), x1),
  +hown: S.Own.at(own, v, two), +hoff: S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))), +hwa: S.Watched.at(Nl.Watched(own, es, xs), m, y, shown, Nl.Spot(b, 0n)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n),
  +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, h: Run(vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}, J.Count(own, es, xs), k1, Cs(vs, b, J.Count(own, es, xs)))) ->
  Tops(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y):
  (+us, (+run, (+ok, (+so, (+fc, (+rp, +last)))))) = h
  +c = J.Count(own, es, xs)
  +x = Keep(vs)
  +ds = {Cs(vs, b, c) : St.Stores()}
  +s = {S.Space{start, lim, Nat.add(960n, b), old, r, y} : S.Space}
  +t = {(Td2.slot(v, Td2.Late(b), q, fq, pg, long(b, q, le)), (Td2.slot(v, b, q, fq, pg, Nl.long.low(b, q, le)), Unit{})) : St.There(ds, v)}
  +e = Wa.same0(ds, v, t, {==})
  +fd = Td2.found(m, b, c, x)
  (us, (run, (ok, (so, ((k1, ((stays(us, vs, G.Rel(), Gr.U(Sl.Slice.links(two)), room, ok, so, {==}, hr), (stays(us, vs, G.On(), 1, room, ok, so, {==}, ho), (stays(us, vs, G.Ent(), Gr.U(c), room, ok, so, {==}, he), ((sp, (fc, (x1, ((%rx : S.Vars.has(Le.Puts(us, vs), G.Ripe(), _); rp), ri)))), stays(us, vs, G.Join(), 0, room, ok, so, {==}, hj))))),
    (last, (Wa.own0(own, v, St.After(ds, v), e, two, hown), (Wa.offers0(es, v, St.After(ds, v), e, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own)))), hoff),
      (Wa.stay(Nl.Watched(own, es, xs), m, y, shown, Td2.Puts(b, c, x), Nl.Spot(b, 0n), Wa.keeps(Tune.layout(), m, shown, notes, ss, lane, s, of, fine, Td2.Puts(b, c, x), in.area(start, lim, b, old, r, y, c, x)), grows(m, b, c, x, hb),
          (%Equal.sym(Nat, List.length(&2, S.Frames(), Nl.Watched(own, es, xs)), c, Nl.watched.len(own, es, xs)) : Wa.Misses(_, Td2.Puts(b, c, x), Nl.Spot(b, 0n));
            misses(c, b, c, x, Nl.Spot(b, 0n), Li.le([b], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}, Unit{}, {==}),
              Li.le([b, c], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{25n}}], Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}}, Li.E.a{Li.E.k{959n}, Li.E.v{0n}}, (hc, Unit{}), {==}))), hwa),
        (Wa.space0(n, v, St.After(ds, v), e, s, hsp),
          (%Equal.sym(St.Stores(), Cs(vs, b, c), Td2.Cs(b, c, x), cs(vs, b, c)) : Lw.Words(Mem(vs, m, b, c), n, ms, St.After(_, v), 1, 0n);
            Td2.words(m, b, c, x, c0, x0, n, ms, v, q, fq, pg, long(b, q, le), Nl.few(c, Wa.before(c, 25n, hc)), Td2.small(x, Td2.keep.few(Td2.Alone(T.D(vs, G.Me()), T.D(vs, G.Mode())))), e0, f0, hwo))))))))),
    now(Mem(vs, m, b, c), start, lim, b, old, r, y, c, (Wa.fst({Nt.Mem.get(Mem(vs, m, b, c), b) == Nt.Wd.num{c} : Nt.Wd}, {Nt.Mem.get(Mem(vs, m, b, c), Td2.Late(b)) == Nt.Wd.num{x} : Nt.Wd}, fd), (x, (Wa.snd({Nt.Mem.get(Mem(vs, m, b, c), b) == Nt.Wd.num{c} : Nt.Wd}, {Nt.Mem.get(Mem(vs, m, b, c), Td2.Late(b)) == Nt.Wd.num{x} : Nt.Wd}, fd), (Td2.keep.few(Td2.Alone(T.D(vs, G.Me()), T.D(vs, G.Mode()))), hc))))))))))

# the places of the two writes
def slots(+v: Mm.Buffers, +vs: List<&2, U32>, +b: Nat, +c: Nat, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q)) -> St.There(Cs(vs, b, c), v):
  (Td2.slot(v, Td2.Late(b), q, fq, pg, long(b, q, le)), (Td2.slot(v, b, q, fq, pg, Nl.long.low(b, q, le)), Unit{}))

def writes(+v: Mm.Buffers, +vs: List<&2, U32>, +b: Nat, +c: Nat, +t: St.There(Cs(vs, b, c), v)) -> J.Writes(v, St.After(Cs(vs, b, c), v), Nil{}, [U32.sub(Ls.At(Nl.Spot(b, 0n)), 2), Ls.At(Nl.Spot(b, 958n))]):
  (Cs(vs, b, c), ({==}, (t, (Inr{({==}, Inr{Inl{Equal.cong(Nat, U32, z => Ls.At(z), Td2.Late(b), Nl.Spot(b, 958n), Equal.sym(Nat, Nl.Spot(b, 958n), Td2.Late(b), spot.late(b)))}})}, (Inr{({==}, Inl{Nl.count.root(b)})}, Unit{})))))

def wrote(+m: H.Mem(), +vs: List<&2, U32>, +b: Nat, +c: Nat, +ls: H.Spots()) -> S.Wrote(m, Mem(vs, m, b, c), Con{Gc.Spot{Nat.sub(Nl.Spot(b, 0n), 1n), 960n}, ls}):
  %Equal.sym(Nat, Nat.sub(Nl.Spot(b, 0n), 1n), b, spot.count(b)) : S.Wrote(m, Mem(vs, m, b, c), Con{Gc.Spot{_, 960n}, ls})
  (Td2.Puts(b, c, Keep(vs)), ({==}, (Inl{(K.le.refl(b), Li.le([b], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{960n}, Li.E.v{0n}}, Unit{}, {==}))}, (Inl{(K.le.right(959n, b), K.le.refl(960n+b))}, Unit{}))))
