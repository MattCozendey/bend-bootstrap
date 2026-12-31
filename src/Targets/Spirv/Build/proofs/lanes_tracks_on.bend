# From what a lane saved to the entries that it has
# =================================================
#
# The state says the words of the slice as they are when the lane saves (N.Task.words of ./lanes_now.bend), and a jump asks for the same in the variables (J.Tracks of ./lanes_jumps.bend). LEMMA whole: when the last entry is offered
# (Ent is Fc, as the phase 1 says), all entries are offers, and the lane has noted no frame since. LEMMA control: so the part of J.Tracks that speaks of variables and of links holds.
# more: how many frames the lane noted since its call. That all of them are at most 24 is a premise here: N.Task.words says it of those at the call only.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Link/proofs/rel.bend as Lr
import ./lanes_holds.bend as H
import ./lanes_words.bend as Lw
import ./lanes_state.bend as S
import ./lanes_now.bend as Nw
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_control.bend as Co
import ./lanes_pops_turn.bend as Pt
import ./lanes_known_on.bend as Ko
import ./lanes_run_sizes.bend as Ra
import ./lanes_save_plain.bend as Sp
import ./lanes_save_sees.bend as Sv
import ./lanes_saves_on.bend as So
import ./lanes_ends_on.bend as Eo
import ./lanes_start_saved.bend as Ns

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

# Small numbers
# -------------

def low(+a: Nat, +h: Gc.Le(a, 25n)) -> Fn.Fits(a):
  N.fits.le(Nu.n32(), a, 25n, h, {==})

def same(+a: Nat, +b: Nat, +ha: Gc.Le(a, 25n), +hb: Gc.Le(b, 25n), e: {Gr.U(a) == Gr.U(b) : U32}) -> {a == b : Nat}:
  K.eq.nat(a, b, (%Fn.eq(a, b, low(a, ha), low(b, hb)) : {_ == True{} : Bool}; (%e : {U32.is_eq(Gr.U(a), _) == True{} : Bool}; Q.eq.same(Gr.U(a)))))

def past(n: Nat, h: Gc.Le(1n+n, n)) -> {False{} == True{} : Bool}:
  match n:
    case 0n:
      h
    case 1n+p:
      past(p, h)

# The words that it saved
# -----------------------

# vu: a view of the slice when the lane has saved, bs: the buffers then
def Views(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +vu: Mm.Buffers, +bs: Mm.Buffers, +start: U32) -> Data:
  Gc.And(So.Sized(two, v), Gc.And(Sc.View(vu, bs, start, Ko.Size(two)), Sc.View(So.Out(two, vs, v), bs, start, Ko.Size(two))))

# a link of vu is that of Out
def out(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +vu: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +q: Nat, +x: U32, +l: Gc.Le(1n+q, 128n), w: Views(two, vs, v, vu, bs, start), h: S.Link.is(vu, two, Gr.U(q), x)) -> S.Link.is(So.Out(two, vs, v), two, Gr.U(q), x):
  match w:
    case Tuple{+s, Tuple{+a, +b}}:
      Equal.trans(Mu(), S.Link(So.Out(two, vs, v), two, Gr.U(q)), S.Link(vu, two, Gr.U(q)), Some{x}, Eo.view.link(two, So.Out(two, vs, v), vu, bs, start, q, So.fits(two, v, s), l, b, a), h)

def both(+m: Mu(), +x: U32, +y: U32, a: {m == Some{x} : Mu()}, b: {m == Some{y} : Mu()}) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Mu(), Some{x}, m, Some{y}, Equal.sym(Mu(), m, Some{x}, a), b))

def six(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +vu: Mm.Buffers, +bs: Mm.Buffers, +start: U32, w: Views(two, vs, v, vu, bs, start)) -> Ns.Six(two, vs, v):
  (+s, _) = w
  Ns.written(two, vs, v, s)

# the variables, from the links that have them
def ent(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +vu: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +x: U32, +w: Views(two, vs, v, vu, bs, start), h: S.Link.is(vu, two, 20, x)) -> {T.D(vs, G.Ent()) == x : U32}:
  both(S.Link(So.Out(two, vs, v), two, 20), T.D(vs, G.Ent()), x, Ns.six.ent(two, vs, v, six(two, vs, v, vu, bs, start, w)), out(two, vs, v, vu, bs, start, 20n, x, {==}, w, h))

def fc(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +vu: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +x: U32, +w: Views(two, vs, v, vu, bs, start), h: S.Link.is(vu, two, 44, x)) -> {So.Fc.on(two, vs, v) == x : U32}:
  both(S.Link(So.Out(two, vs, v), two, 44), So.Fc.on(two, vs, v), x, Ns.six.fc(two, vs, v, six(two, vs, v, vu, bs, start, w)), out(two, vs, v, vu, bs, start, 44n, x, {==}, w, h))

def ripe(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +vu: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +x: U32, +w: Views(two, vs, v, vu, bs, start), h: S.Link.is(vu, two, 45, x)) -> {T.D(vs, G.Ripe()) == x : U32}:
  both(S.Link(So.Out(two, vs, v), two, 45), T.D(vs, G.Ripe()), x, Ns.six.ripe(two, vs, v, six(two, vs, v, vu, bs, start, w)), out(two, vs, v, vu, bs, start, 45n, x, {==}, w, h))

# How many entries
# ----------------

# n: all frames that the lane watches, a: its offers with a call given, with the own work. The save may pass over one more
def met(b: Bool, +n: Nat, +a: Nat, +f: U32, +n25: Gc.Le(n, 25n), +hn: Gc.Le(1n+n, 25n), +ha: Gc.Le(a, n), +a25: Gc.Le(a, 25n), +ef: {Gr.U(n) == f : U32}, e: {Sp.Fc.now(b, f) == Gr.U(a) : U32}) -> {n == a : Nat}:
  match b:
    case False{}:
      same(n, a, n25, a25, Equal.trans(U32, Gr.U(n), f, Gr.U(a), ef, e))
    case True{}:
      +g = {Equal.trans(U32, Gr.U(1n+n), U32.add(Gr.U(n), 1), Gr.U(a), Equal.sym(U32, U32.add(Gr.U(n), 1), Gr.U(1n+n), Pt.next(n)), Equal.trans(U32, U32.add(Gr.U(n), 1), U32.add(f, 1), Gr.U(a), Equal.cong(U32, U32, x => U32.add(x, 1), Gr.U(n), f, ef), e)) : {Gr.U(1n+n) == Gr.U(a) : U32}}
      K.ff({n == a : Nat}, past(n, (%Equal.sym(Nat, 1n+n, a, same(1n+n, a, hn, a25, g)) : Gc.Le(_, n); ha)))

def len(xs: List<&2, S.Entry>, +ys: List<&2, S.Entry>) -> {List.length(&2, S.Entry, List.append(&2, S.Entry, xs, ys)) == Nat.add(List.length(&2, S.Entry, xs), List.length(&2, S.Entry, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, S.Entry, List.append(&2, S.Entry, rest, ys)), Nat.add(List.length(&2, S.Entry, rest), List.length(&2, S.Entry, ys)), len(rest, ys))

def most(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +k: Nat, h: J.Split(own, es, k)) -> Gc.Le(k, J.Offered(own, es)):
  match h:
    case Tuple{+ds, Tuple{+os, Tuple{+e, Tuple{_, Tuple{_, +q}}}}}:
      +o = S.Own.count(own)
      +a = List.length(&2, S.Entry, ds)
      +b = List.length(&2, S.Entry, os)
      %Equal.sym(Nat, k, Nat.add(o, a), q) : Gc.Le(_, J.Offered(own, es))
      %Equal.sym(List<&2, S.Entry>, es, List.append(&2, S.Entry, ds, os), e) : Gc.Le(Nat.add(o, a), Nat.add(o, List.length(&2, S.Entry, _)))
      %Equal.sym(Nat, List.length(&2, S.Entry, List.append(&2, S.Entry, ds, os)), Nat.add(a, b), len(ds, os)) : Gc.Le(Nat.add(o, a), Nat.add(o, _))
      Li.le([o, a, b], [], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Unit{}, {==})

def nil.of(-A: Data, xs: List<&2, A>, h: Gc.Le(List.length(&2, A, xs), 0n)) -> {xs == Nil{} : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      K.ff({Con{x, rest} == Nil{} : List<&2, A>}, h)

# n frames: o offers with the own work, x noted at the call, y noted since. They are not more than the offers
def rest.x(+o: Nat, +x: Nat, +y: Nat, +h: Gc.Le(Nat.add(Nat.add(o, x), y), o)) -> Gc.Le(x, 0n):
  Li.le([o, x, y], [Li.Two{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.E.v{0n}}], Li.E.v{1n}, Li.E.k{0n}, (h, Unit{}), {==})

def rest.y(+o: Nat, +x: Nat, +y: Nat, +h: Gc.Le(Nat.add(Nat.add(o, x), y), o)) -> Gc.Le(y, 0n):
  Li.le([o, x, y], [Li.Two{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.E.v{0n}}], Li.E.v{2n}, Li.E.k{0n}, (h, Unit{}), {==})

# the first offer that nobody may have yet is behind them all
def ripe.of(+o: Nat, +x: U32, +two: Nat, +vu: Mm.Buffers, +l20: S.Link.is(vu, two, 20, Gr.U(o)), h: Gc.Alt({x == Gr.U(o) : U32}, Gc.And({o == 8n : Nat}, Hp.Ex(U32, y => Gc.And(S.Link.is(vu, two, 20, y), Gc.And(S.Yes(U32.is_le(8, x)), S.Yes(U32.is_le(x, y)))))))) -> {x == Gr.U(o) : U32}:
  match h:
    case Inl{e}:
      e
    case Inr{Tuple{+e, Tuple{+y, Tuple{l, Tuple{+a, b}}}}}:
      +ey = {(%e : {y == Gr.U(_) : U32}; both(S.Link(vu, two, 20), y, Gr.U(o), l, l20)) : {y == 8 : U32}}
      +b8 = {(%ey : S.Yes(U32.is_le(x, _)); b) : S.Yes(U32.is_le(x, 8))}
      %Equal.sym(Nat, o, 8n, e) : {x == Gr.U(_) : U32}
      Equal.trans(U32, x, Gr.U(U32.to_nat(x)), 8, Equal.sym(U32, Gr.U(U32.to_nat(x)), x, Ra.as.nat(x)), Equal.cong(Nat, U32, n => Gr.U(n), U32.to_nat(x), 8n, Li.le.eq(U32.to_nat(x), 8n, Q.le.nat(x, 8, b8), Q.le.nat(8, x, a))))

# THE CONTROL HALF of J.Tracks, when all entries are offered. o: how many they are
def Control(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +vs: Vs(), +v: Mm.Buffers, +two: Nat) -> Data:
  +o = J.Offered(own, es)
  Gc.And(Gc.And(S.Vars.has(vs, G.Ent(), Gr.U(o)), J.Counted(own, es, o, o, vs)), Gc.And(Gc.Le(o, 8n), Gc.And(S.Own.at(own, v, two), S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))))))

# x in place of the value of a variable
def has(+vs: Vs(), +i: U32, +x: U32, +r: Le.Room(vs), +o: Le.Yes(Le.Ok(i)), e: {T.D(vs, i) == x : U32}) -> S.Vars.has(vs, i, x):
  %e : S.Vars.has(vs, i, _)
  T.held(vs, i, r, o)

# back over the save
def back(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +vu: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +q: Nat, +x: U32, +l: Gc.Le(1n+q, 128n), o: Sv.Other(Gr.U(q)), +w: Views(two, vs, v, vu, bs, start), h: S.Link.is(vu, two, Gr.U(q), x)) -> S.Link.is(v, two, Gr.U(q), x):
  Ns.off(two, vs, v, Gr.U(q), x, Ns.stays(two, vs, v, q, K.p2.fst(So.Sized(two, v), Gc.And(Sc.View(vu, bs, start, Ko.Size(two)), Sc.View(So.Out(two, vs, v), bs, start, Ko.Size(two))), w), l, o), out(two, vs, v, vu, bs, start, q, x, l, w, h))

# the two words of the offer j
def Same.entry(+two: Nat, +v: Mm.Buffers, +vu: Mm.Buffers, +j: Nat) -> Data:
  Gc.And({S.Link(v, two, Gr.U(Nat.add(64n, Nat.double(j)))) == S.Link(vu, two, Gr.U(Nat.add(64n, Nat.double(j)))) : Mu()}, {S.Link(v, two, U32.inc(Gr.U(Nat.add(64n, Nat.double(j))))) == S.Link(vu, two, U32.inc(Gr.U(Nat.add(64n, Nat.double(j))))) : Mu()})

def same.link(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +vu: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +q: Nat, +l: Gc.Le(1n+q, 128n), w: Views(two, vs, v, vu, bs, start), e: Ns.Stays(two, vs, v, Gr.U(q))) -> {S.Link(v, two, Gr.U(q)) == S.Link(vu, two, Gr.U(q)) : Mu()}:
  match w:
    case Tuple{+s, Tuple{+a, +b}}:
      Equal.trans(Mu(), S.Link(v, two, Gr.U(q)), S.Link(So.Out(two, vs, v), two, Gr.U(q)), S.Link(vu, two, Gr.U(q)), Equal.sym(Mu(), S.Link(So.Out(two, vs, v), two, Gr.U(q)), S.Link(v, two, Gr.U(q)), e), Eo.view.link(two, So.Out(two, vs, v), vu, bs, start, q, So.fits(two, v, s), l, b, a))

def entry(j: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +vu: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +w: Views(two, vs, v, vu, bs, start), +h: Gc.Le(1n+j, 8n)) -> Same.entry(two, v, vu, j):
  match j:
    case 0n:
      (same.link(two, vs, v, vu, bs, start, 64n, {==}, w, Ns.stays(two, vs, v, 64n, K.p2.fst(So.Sized(two, v), Gc.And(Sc.View(vu, bs, start, Ko.Size(two)), Sc.View(So.Out(two, vs, v), bs, start, Ko.Size(two))), w), {==}, Ns.six(64, {==}, {==}, {==}, {==}, {==}, {==}))), same.link(two, vs, v, vu, bs, start, 65n, {==}, w, Ns.stays(two, vs, v, 65n, K.p2.fst(So.Sized(two, v), Gc.And(Sc.View(vu, bs, start, Ko.Size(two)), Sc.View(So.Out(two, vs, v), bs, start, Ko.Size(two))), w), {==}, Ns.six(65, {==}, {==}, {==}, {==}, {==}, {==}))))
    case 1n:
      (same.link(two, vs, v, vu, bs, start, 66n, {==}, w, Ns.stays(two, vs, v, 66n, K.p2.fst(So.Sized(two, v), Gc.And(Sc.View(vu, bs, start, Ko.Size(two)), Sc.View(So.Out(two, vs, v), bs, start, Ko.Size(two))), w), {==}, Ns.six(66, {==}, {==}, {==}, {==}, {==}, {==}))), same.link(two, vs, v, vu, bs, start, 67n, {==}, w, Ns.stays(two, vs, v, 67n, K.p2.fst(So.Sized(two, v), Gc.And(Sc.View(vu, bs, start, Ko.Size(two)), Sc.View(So.Out(two, vs, v), bs, start, Ko.Size(two))), w), {==}, Ns.six(67, {==}, {==}, {==}, {==}, {==}, {==}))))
    case 2n:
      (same.link(two, vs, v, vu, bs, start, 68n, {==}, w, Ns.stays(two, vs, v, 68n, K.p2.fst(So.Sized(two, v), Gc.And(Sc.View(vu, bs, start, Ko.Size(two)), Sc.View(So.Out(two, vs, v), bs, start, Ko.Size(two))), w), {==}, Ns.six(68, {==}, {==}, {==}, {==}, {==}, {==}))), same.link(two, vs, v, vu, bs, start, 69n, {==}, w, Ns.stays(two, vs, v, 69n, K.p2.fst(So.Sized(two, v), Gc.And(Sc.View(vu, bs, start, Ko.Size(two)), Sc.View(So.Out(two, vs, v), bs, start, Ko.Size(two))), w), {==}, Ns.six(69, {==}, {==}, {==}, {==}, {==}, {==}))))
    case 3n:
      (same.link(two, vs, v, vu, bs, start, 70n, {==}, w, Ns.stays(two, vs, v, 70n, K.p2.fst(So.Sized(two, v), Gc.And(Sc.View(vu, bs, start, Ko.Size(two)), Sc.View(So.Out(two, vs, v), bs, start, Ko.Size(two))), w), {==}, Ns.six(70, {==}, {==}, {==}, {==}, {==}, {==}))), same.link(two, vs, v, vu, bs, start, 71n, {==}, w, Ns.stays(two, vs, v, 71n, K.p2.fst(So.Sized(two, v), Gc.And(Sc.View(vu, bs, start, Ko.Size(two)), Sc.View(So.Out(two, vs, v), bs, start, Ko.Size(two))), w), {==}, Ns.six(71, {==}, {==}, {==}, {==}, {==}, {==}))))
    case 4n:
      (same.link(two, vs, v, vu, bs, start, 72n, {==}, w, Ns.stays(two, vs, v, 72n, K.p2.fst(So.Sized(two, v), Gc.And(Sc.View(vu, bs, start, Ko.Size(two)), Sc.View(So.Out(two, vs, v), bs, start, Ko.Size(two))), w), {==}, Ns.six(72, {==}, {==}, {==}, {==}, {==}, {==}))), same.link(two, vs, v, vu, bs, start, 73n, {==}, w, Ns.stays(two, vs, v, 73n, K.p2.fst(So.Sized(two, v), Gc.And(Sc.View(vu, bs, start, Ko.Size(two)), Sc.View(So.Out(two, vs, v), bs, start, Ko.Size(two))), w), {==}, Ns.six(73, {==}, {==}, {==}, {==}, {==}, {==}))))
    case 5n:
      (same.link(two, vs, v, vu, bs, start, 74n, {==}, w, Ns.stays(two, vs, v, 74n, K.p2.fst(So.Sized(two, v), Gc.And(Sc.View(vu, bs, start, Ko.Size(two)), Sc.View(So.Out(two, vs, v), bs, start, Ko.Size(two))), w), {==}, Ns.six(74, {==}, {==}, {==}, {==}, {==}, {==}))), same.link(two, vs, v, vu, bs, start, 75n, {==}, w, Ns.stays(two, vs, v, 75n, K.p2.fst(So.Sized(two, v), Gc.And(Sc.View(vu, bs, start, Ko.Size(two)), Sc.View(So.Out(two, vs, v), bs, start, Ko.Size(two))), w), {==}, Ns.six(75, {==}, {==}, {==}, {==}, {==}, {==}))))
    case 6n:
      (same.link(two, vs, v, vu, bs, start, 76n, {==}, w, Ns.stays(two, vs, v, 76n, K.p2.fst(So.Sized(two, v), Gc.And(Sc.View(vu, bs, start, Ko.Size(two)), Sc.View(So.Out(two, vs, v), bs, start, Ko.Size(two))), w), {==}, Ns.six(76, {==}, {==}, {==}, {==}, {==}, {==}))), same.link(two, vs, v, vu, bs, start, 77n, {==}, w, Ns.stays(two, vs, v, 77n, K.p2.fst(So.Sized(two, v), Gc.And(Sc.View(vu, bs, start, Ko.Size(two)), Sc.View(So.Out(two, vs, v), bs, start, Ko.Size(two))), w), {==}, Ns.six(77, {==}, {==}, {==}, {==}, {==}, {==}))))
    case 7n:
      (same.link(two, vs, v, vu, bs, start, 78n, {==}, w, Ns.stays(two, vs, v, 78n, K.p2.fst(So.Sized(two, v), Gc.And(Sc.View(vu, bs, start, Ko.Size(two)), Sc.View(So.Out(two, vs, v), bs, start, Ko.Size(two))), w), {==}, Ns.six(78, {==}, {==}, {==}, {==}, {==}, {==}))), same.link(two, vs, v, vu, bs, start, 79n, {==}, w, Ns.stays(two, vs, v, 79n, K.p2.fst(So.Sized(two, v), Gc.And(Sc.View(vu, bs, start, Ko.Size(two)), Sc.View(So.Out(two, vs, v), bs, start, Ko.Size(two))), w), {==}, Ns.six(79, {==}, {==}, {==}, {==}, {==}, {==}))))
    case 8n+(+p):
      K.ff(Same.entry(two, v, vu, 8n+p), h)

def succ(+j: Nat, +n: Nat, +h: Gc.Le(Nat.add(j, 1n+n), 8n)) -> Gc.Le(Nat.add(1n+j, n), 8n):
  %K.add.succ(j, n) : Gc.Le(_, 8n)
  h

def two.of(+two: Nat, +v: Mm.Buffers, +vu: Mm.Buffers, +j: Nat, +x: U32, +y: U32, e: Same.entry(two, v, vu, j), a: S.Link.is(vu, two, Gr.U(Nat.add(64n, Nat.double(j))), x), b: S.Link.is(vu, two, U32.inc(Gr.U(Nat.add(64n, Nat.double(j)))), y)) -> Gc.And(S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(j))), x), S.Link.is(v, two, U32.inc(Gr.U(Nat.add(64n, Nat.double(j)))), y)):
  match e:
    case Tuple{p, q}:
      (Equal.trans(Mu(), S.Link(v, two, Gr.U(Nat.add(64n, Nat.double(j)))), S.Link(vu, two, Gr.U(Nat.add(64n, Nat.double(j)))), Some{x}, p, a), Equal.trans(Mu(), S.Link(v, two, U32.inc(Gr.U(Nat.add(64n, Nat.double(j))))), S.Link(vu, two, U32.inc(Gr.U(Nat.add(64n, Nat.double(j))))), Some{y}, q, b))

def offers.back(es: List<&2, S.Entry>, +j: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +vu: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +w: Views(two, vs, v, vu, bs, start), +h: Gc.Le(Nat.add(j, List.length(&2, S.Entry, es)), 8n), a: S.Offers.at(es, vu, two, Gr.U(Nat.add(64n, Nat.double(j))))) -> S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(j)))):
  match es a:
    case Nil{} _:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest} Tuple{Tuple{a1, a2}, b}:
      +g = {succ(j, List.length(&2, S.Entry, rest), h) : Gc.Le(Nat.add(1n+j, List.length(&2, S.Entry, rest)), 8n)}
      (two.of(two, v, vu, j, 0, 4, entry(j, two, vs, v, vu, bs, start, w, K.le.trans(1n+j, Nat.add(1n+j, List.length(&2, S.Entry, rest)), 8n, K.le.add(1n+j, List.length(&2, S.Entry, rest)), g)), a1, a2), Co.offers.next(rest, j, v, two, offers.back(rest, 1n+j, two, vs, v, vu, bs, start, w, g, Co.offers.back(rest, j, vu, two, b))))
    case Con{S.Entry{+id, _, +p, _}, +rest} Tuple{Tuple{a1, a2}, b}:
      +g = {succ(j, List.length(&2, S.Entry, rest), h) : Gc.Le(Nat.add(1n+j, List.length(&2, S.Entry, rest)), 8n)}
      (two.of(two, v, vu, j, S.Bytes(id), S.Phase.number(p), entry(j, two, vs, v, vu, bs, start, w, K.le.trans(1n+j, Nat.add(1n+j, List.length(&2, S.Entry, rest)), 8n, K.le.add(1n+j, List.length(&2, S.Entry, rest)), g)), a1, a2), Co.offers.next(rest, j, v, two, offers.back(rest, 1n+j, two, vs, v, vu, bs, start, w, g, Co.offers.back(rest, j, vu, two, b))))

def own.back(o: Maybe<&2, S.Own>, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +vu: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +w: Views(two, vs, v, vu, bs, start), h: S.Own.at(o, vu, two)) -> S.Own.at(o, v, two):
  match o h:
    case None{} _:
      Unit{}
    case Some{S.Own{+id, _, _}} Tuple{a, Tuple{b, c}}:
      (back(two, vs, v, vu, bs, start, 64n, S.Bytes(id), {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), w, a), (back(two, vs, v, vu, bs, start, 65n, 3, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), w, b), back(two, vs, v, vu, bs, start, 102n, S.Bytes(id), {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), w, c)))

# LEMMA. ph: Ent is Fc, which the phase 1 says. few: the premise
def control(+own: Maybe<&2, S.Own>, +c: Ss.Call, +k: Nt.Wd, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +ys: Nw.Halfs(), +two: Nat, +vs: Vs(), +v: Mm.Buffers, +vu: Mm.Buffers, +bs: Mm.Buffers, +start: U32, cs: S.Cells, +s: S.Space, +r: Le.Room(vs), +w: Views(two, vs, v, vu, bs, start), +ph: {T.D(vs, G.Ent()) == T.D(vs, G.Fc()) : U32}, +few: Gc.Le(Nat.add(Nw.Task.count(own, es, xs), List.length(&2, Nw.Half, ys)), 24n),
  h: Nw.Task.words(own, c, k, es, xs, ys, vu, two, cs, s)) -> Gc.And(Control(own, es, vs, v, two), Gc.And({xs == Nil{} : List<&2, S.Noted>}, {ys == Nil{} : Nw.Halfs()})):
  match cs h:
    case S.Cells{_, _, _, _} Tuple{Tuple{+ds, Tuple{+os, Tuple{+e, Tuple{+op, Tuple{+wt, Tuple{+h8, Tuple{+l44, Tuple{+x, Tuple{+l45, +rp}}}}}}}}}, Tuple{+l20, Tuple{ow, Tuple{of, _}}}}:
      +o = J.Offered(own, es)
      +a = Nat.add(S.Own.count(own), List.length(&2, S.Entry, ds))
      +lx = List.length(&2, S.Noted, xs)
      +ly = List.length(&2, Nw.Half, ys)
      +n = Nat.add(Nat.add(o, lx), ly)
      +sa = {(ds, (os, (e, (op, (wt, {==}))))) : J.Split(own, es, a)}
      +ao = {most(own, es, a, sa) : Gc.Le(a, o)}
      +on = {Li.le([o, lx, ly], [], Li.E.v{0n}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}, Unit{}, {==}) : Gc.Le(o, n)}
      +an = {K.le.trans(a, o, n, ao, on) : Gc.Le(a, n)}
      +n25 = {K.le.trans(n, 24n, 25n, few, {==}) : Gc.Le(n, 25n)}
      +en = {ent(two, vs, v, vu, bs, start, Gr.U(n), w, l20) : {T.D(vs, G.Ent()) == Gr.U(n) : U32}}
      +na = {met(So.Over(two, vs, v), n, a, T.D(vs, G.Fc()), n25, few, an, K.le.trans(a, n, 25n, an, n25), Equal.trans(U32, Gr.U(n), T.D(vs, G.Ent()), T.D(vs, G.Fc()), Equal.sym(U32, T.D(vs, G.Ent()), Gr.U(n), en), ph), fc(two, vs, v, vu, bs, start, Gr.U(a), w, l44)) : {n == a : Nat}}
      +no = {(%Equal.sym(Nat, n, a, na) : Gc.Le(_, o); ao) : Gc.Le(n, o)}
      +eq = {Li.le.eq(n, o, no, on) : {n == o : Nat}}
      +ao2 = {Equal.trans(Nat, a, n, o, Equal.sym(Nat, n, a, na), eq) : {a == o : Nat}}
      +eo = {(%eq : {T.D(vs, G.Ent()) == Gr.U(_) : U32}; en) : {T.D(vs, G.Ent()) == Gr.U(o) : U32}}
      +fo = {Equal.trans(U32, T.D(vs, G.Fc()), T.D(vs, G.Ent()), Gr.U(o), Equal.sym(U32, T.D(vs, G.Ent()), T.D(vs, G.Fc()), ph), eo) : {T.D(vs, G.Fc()) == Gr.U(o) : U32}}
      +xo = {ripe.of(o, x, two, vu, (%eq : S.Link.is(vu, two, 20, Gr.U(_)); l20), rp) : {x == Gr.U(o) : U32}}
      +ro = {Equal.trans(U32, T.D(vs, G.Ripe()), x, Gr.U(o), ripe(two, vs, v, vu, bs, start, x, w, l45), xo) : {T.D(vs, G.Ripe()) == Gr.U(o) : U32}}
      (((has(vs, G.Ent(), Gr.U(o), r, {==}, eo), ((%ao2 : J.Split(own, es, _); sa), (has(vs, G.Fc(), Gr.U(o), r, {==}, fo), (o, (has(vs, G.Ripe(), Gr.U(o), r, {==}, ro), Inl{{==}}))))), (h8, (own.back(own, two, vs, v, vu, bs, start, w, ow), offers.back(es, S.Own.count(own), two, vs, v, vu, bs, start, w, h8, of)))),
        (nil.of(S.Noted, xs, rest.x(o, lx, ly, no)), nil.of(Nw.Half, ys, rest.y(o, lx, ly, no))))

# With the memory of now
# ----------------------

# what the memory has at the turn. The last clause, J.Last, says that the lane watches the word of its last entry: see L.Watches
def Memory(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +vs: Vs(), +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, cs: S.Cells, +s: S.Space) -> Data:
  match cs:
    case S.Cells{+m, +shown, _, _}:
      Gc.And(S.Watched.at(S.Watched.own(own, False{}, S.Watched.entries(es, Nil{})), m, S.Space.lay(s), shown, S.Space.watch(s, 0n)), Gc.And(S.Space.at(n, v, s), Gc.And(Lw.Words(m, n, ms, v, 1, 0n), J.Last(J.Offered(own, es), J.Offered(own, es), vs, v, two, s))))

def At(+c: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +vs: Vs(), +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +s: S.Space) -> Data:
  Hp.Ex(Nat, k => Gc.And(Gc.And(S.Vars.has(vs, G.Rel(), Ko.Rel(two)), Gc.And(S.Vars.has(vs, G.On(), 1), Gc.And(S.Vars.has(vs, G.Ent(), Gr.U(c)), Gc.And(J.Counted(own, es, c, k, vs), S.Vars.has(vs, G.Join(), J.Bit(False{})))))),
    Gc.And(J.Last(c, k, vs, v, two, s), Gc.And(S.Own.at(own, v, two), Gc.And(S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))),
      Gc.And(S.Watched.at(S.Watched.own(own, False{}, S.Watched.entries(es, S.Watched.noted(Nil{}))), m, S.Space.lay(s), shown, S.Space.watch(s, 0n)), Gc.And(S.Space.at(n, v, s), Lw.Words(m, n, ms, v, 1, 0n))))))))

# LEMMA
def tracks(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +vs: Vs(), +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, cs: S.Cells, +s: S.Space, +rl: S.Vars.has(vs, G.Rel(), Ko.Rel(two)), +on: S.Vars.has(vs, G.On(), 1), +jn: S.Vars.has(vs, G.Join(), 0), c: Control(own, es, vs, v, two), m: Memory(own, es, vs, v, n, ms, two, cs, s)) -> J.Tracks(own, es, Nil{}, False{}, False{}, vs, v, n, ms, two, cs, s):
  match cs c m:
    case S.Cells{+m0, +shown, _, _} Tuple{Tuple{a, b}, Tuple{_, Tuple{d, e}}} Tuple{f, Tuple{g, Tuple{i, l}}}:
      +o = J.Offered(own, es)
      %Equal.sym(Nat, Nat.add(o, 0n), o, K.add.zero(o)) : At(_, own, es, vs, v, n, ms, two, m0, shown, s)
      (o, ((rl, (on, (a, (b, jn)))), (l, (d, (e, (f, (g, i)))))))
