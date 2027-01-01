# What the rule of a lane says of a touch
# =======================================
#
# ./lanes_kept_rule.bend: a turn on the way from a call to the next one loads and stores only the words of the memory that the rule of its lane allows. LEMMA own: these words are the lane's own (Cells.own of ./lanes_walk_reads.bend).
# The rule says nothing of the other buffers, and nothing of the word 0 when it is stored: Rest asks for that. It allows the watched frames too, since the collector uses them: so it does not say that a turn leaves the noted words alone.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/double.bend as Db
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/own_seen.bend as Os
import ../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../../../../Compiler/Runtime/proofs/low_seen.bend as Lw9
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/may_memory.bend as Mo
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_block.bend as Bl
import ./lanes_host_starts.bend as Hs
import ./lanes_marked.bend as Ma
import ./lanes_x2_lives.bend as Xl
import ./lanes_rest_cells_told.bend as Rc
import ./kept_here.bend as Hk
import ./lanes_kept_rule.bend as Kr
import ./lanes_here_thin.bend as Ht
import ./lanes_walk_turn.bend as Wt
import ./lanes_walk_reads.bend as Wr

def Spots() -> Data:
  List<&2, Gc.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

# Halves and words
# ----------------

def low(+i: U32) -> Gc.Le(Nat.double(Mo.Word.of(i)), U32.to_nat(i)):
  %Equal.sym(Nat, Mo.Word.of(i), Q.half(U32.to_nat(i)), Rc.half.is(i)) : Gc.Le(Nat.double(_), U32.to_nat(i))
  Rc.half.low(U32.to_nat(i))

def high(+i: U32) -> Gc.Le(U32.to_nat(i), 1n+Nat.double(Mo.Word.of(i))):
  %Equal.sym(Nat, Mo.Word.of(i), Q.half(U32.to_nat(i)), Rc.half.is(i)) : Gc.Le(U32.to_nat(i), 1n+Nat.double(_))
  Rc.half.up(U32.to_nat(i))

# a word has a number below 2^32
def few(+i: U32) -> Gc.Le(Mo.Word.of(i), Hs.Word.count()):
  +x = Mo.Word.of(i)
  K.le.trans(x, U32.to_nat(i), Hs.Word.count(), K.le.trans(x, Nat.double(x), U32.to_nat(i), Xl.double.le(x), low(i)), Hs.word.le(i))

def above(+n: Nat, +a: Nat, +x: Nat, +hi: Gc.Le(1n+x, Nat.add(n, a))) -> Gc.Le(2n+Nat.double(x), Nat.add(Nat.double(n), Nat.double(a))):
  %Db.double.add(n, a) : Gc.Le(2n+Nat.double(x), _)
  Ma.double.le(1n+x, Nat.add(n, a), hi)

def among.le(+p: Nat, +da: Nat, +dn: Nat, +x: Nat, +dw: Nat, +h0: Gc.Le(Nat.add(da, p), x), +h1: Gc.Le(x, 1n+dw), +h2: Gc.Le(2n+dw, Nat.add(dn, da))) -> Gc.Le(1n+p, dn):
  Li.lin([p, da, dn, x, dw], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{0n}}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}}],
    Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{2n}, {==}, (h0, (h1, (h2, {==}))))

# the word of i is one of the n words from a on
def among(+n: Nat, +a: Nat, +i: U32, +lo: Gc.Le(a, Mo.Word.of(i)), +hi: Gc.Le(1n+Mo.Word.of(i), Nat.add(n, a))) -> Wt.Among(Nat.double(n), Nat.double(a), i):
  +x = {U32.to_nat(i) : Nat}
  +da = Nat.double(a)
  +w = Mo.Word.of(i)
  +p = Nat.sub(x, da)
  +l1 = {K.le.trans(da, Nat.double(w), x, Ma.double.le(a, w, lo), low(i)) : Gc.Le(da, x)}
  +e = {K.le.sub(da, x, l1) : {Nat.add(da, p) == x : Nat}}
  (p, (among.le(p, da, Nat.double(n), x, Nat.double(w), (%e : Gc.Le(Nat.add(da, p), _); K.le.refl(Nat.add(da, p))), high(i), above(n, a, w, hi)),
    Equal.trans(U32, i, Gr.U(x), Gr.U(Nat.add(da, p)), Equal.sym(U32, Gr.U(x), i, Ar.as.nat(i)), Equal.cong(Nat, U32, z => Gr.U(z), x, Nat.add(da, p), Equal.sym(Nat, Nat.add(da, p), x, e)))))

# In a place, and out of it
# -------------------------

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def no.yes(-G: Type, e: {True{} == False{} : Bool}) -> G:
  K.ff(G, Equal.sym(Bool, True{}, False{}, e))

def or.of(a: Bool, +b: Bool, h: Yes(a || b)) -> Gc.Alt(Yes(a), Yes(b)):
  match a h:
    case True{} _:
      Inl{{==}}
    case False{} h:
      Inr{h}

def spot.at(+rest: Spots(), +a: Nat, +n: Nat, +i: U32, h: Gc.Alt(Yes(Nat.is_le(a, Mo.Word.of(i)) && Nat.is_lt(Mo.Word.of(i), Nat.add(n, a))), Yes(Os.In(rest, Mo.Word.of(i)))), next: Yes(Os.In(rest, Mo.Word.of(i))) -> Wt.Spot(rest, i)) -> Gc.Alt(Wt.Among(Nat.double(n), Nat.double(a), i), Wt.Spot(rest, i)):
  match h:
    case Inl{+e}:
      +b1 = Nat.is_le(a, Mo.Word.of(i))
      +b2 = Nat.is_lt(Mo.Word.of(i), Nat.add(n, a))
      Inl{among(n, a, i, K.and.l(b1, b2, e), K.lt.le(Mo.Word.of(i), Nat.add(n, a), K.and.r(b1, b2, e)))}
    case Inr{e}:
      Inr{next(e)}

# a word of one of the places ps
def spot(ps: Spots(), +i: U32, h: Yes(Os.In(ps, Mo.Word.of(i)))) -> Wt.Spot(ps, i):
  match ps:
    case Nil{}:
      K.ff(Empty, h)
    case Con{Gc.Spot{+a, +n}, +rest}:
      spot.at(rest, a, n, i, or.of(Nat.is_le(a, Mo.Word.of(i)) && Nat.is_lt(Mo.Word.of(i), Nat.add(n, a)), Os.In(rest, Mo.Word.of(i)), h), e => spot(rest, i, e))

def le.no(+a: Nat, +x: Nat, +e: No(Nat.is_le(a, x)), h: Gc.Alt(Gc.Le(a, x), Gc.Le(1n+x, a))) -> Gc.Le(1n+x, a):
  match h:
    case Inl{g}:
      no.yes(Gc.Le(1n+x, a), Equal.trans(Bool, True{}, Nat.is_le(a, x), False{}, Equal.sym(Bool, Nat.is_le(a, x), True{}, g), e))
    case Inr{g}:
      g

def out.of(b1: Bool, b2: Bool, +a: Nat, +n: Nat, +x: Nat, +rest: Bool, +e1: {Nat.is_le(a, x) == b1 : Bool}, +e2: {Nat.is_lt(x, Nat.add(n, a)) == b2 : Bool}, h: No((b1 && b2) || rest)) -> Gc.And(Gc.Alt(Gc.Le(1n+x, a), Gc.Le(Nat.add(n, a), x)), No(rest)):
  match b1 b2 e1 e2 h:
    case False{} _ +e1 _ h:
      (Inl{le.no(a, x, e1, M.le.or(a, x))}, h)
    case True{} False{} _ +e2 h:
      (Inr{K.lt.not(x, Nat.add(n, a), e2)}, h)
    case True{} True{} _ _ h:
      no.yes(Gc.And(Gc.Alt(Gc.Le(1n+x, a), Gc.Le(Nat.add(n, a), x)), No(rest)), h)

def out(+a: Nat, +n: Nat, +x: Nat, +rest: Bool, h: No((Nat.is_le(a, x) && Nat.is_lt(x, Nat.add(n, a))) || rest)) -> Gc.And(Gc.Alt(Gc.Le(1n+x, a), Gc.Le(Nat.add(n, a), x)), No(rest)):
  out.of(Nat.is_le(a, x), Nat.is_lt(x, Nat.add(n, a)), a, n, x, rest, {==}, {==}, h)

def either(+a: Nat, +x: Nat, h: Gc.Alt(Gc.Le(a, x), Gc.Le(1n+x, a))) -> Gc.Alt(Gc.Le(1n+x, a), Gc.Le(a, x)):
  match h:
    case Inl{g}:
      Inr{g}
    case Inr{g}:
      Inl{g}

def gap.out(n: Nat, +a: Nat, +ps: Spots(), +x: Nat, h: No(Os.In(Kp.app(Hk.Gap.of(n, a), ps), x))) -> Gc.And(Gc.Alt(Gc.Le(1n+x, a), Gc.Le(Nat.add(n, a), x)), No(Os.In(ps, x))):
  match n:
    case 0n:
      (either(a, x, M.le.or(a, x)), h)
    case 1n+(+p):
      out(a, 1n+p, x, Os.In(ps, x), h)

# b is not above a and what lies between them
def up.of(+b: Nat, +a: Nat, h: Gc.Alt(Gc.Le(a, b), Gc.Le(1n+b, a))) -> Gc.Le(b, Nat.add(Nat.sub(b, a), a)):
  match h:
    case Inl{+g}:
      +d = Nat.sub(b, a)
      +e = {Equal.trans(Nat, Nat.add(d, a), Nat.add(a, d), b, K.add.comm(d, a), K.le.sub(a, b, g)) : {Nat.add(d, a) == b : Nat}}
      %e : Gc.Le(_, Nat.add(d, a))
      K.le.refl(Nat.add(d, a))
    case Inr{+g}:
      K.le.trans(b, a, Nat.add(Nat.sub(b, a), a), K.le.trans(b, 1n+b, a, K.le.succ(b, b, K.le.refl(b)), g), K.le.right(Nat.sub(b, a), a))

def up(+b: Nat, +a: Nat) -> Gc.Le(b, Nat.add(Nat.sub(b, a), a)):
  up.of(b, a, M.le.or(a, b))

# Which of the lane's places
# --------------------------

def Places(+w: Nat, +start: Nat, +room: Nat, +old: Nat, +x: Nat) -> Data:
  Gc.Alt(Gc.And(Gc.Le(w, x), Gc.Le(1n+x, Nat.add(960n, w))), Gc.Alt(Gc.And(Gc.Le(start, x), Gc.Le(1n+x, room)), Gc.Le(old, x)))

def places(+w: Nat, +start: Nat, +room: Nat, +old: Nat, +x: Nat, +lo: Gc.Le(w, x), f: Gc.Alt(Gc.Le(1n+x, Nat.add(959n, w)), Gc.Le(Nat.add(Nat.sub(start, Nat.add(959n, w)), Nat.add(959n, w)), x)), g: Gc.Alt(Gc.Le(1n+x, room), Gc.Le(Nat.add(Nat.sub(old, room), room), x))) -> Places(w, start, room, old, x):
  match f g:
    case Inl{h} _:
      Inl{(lo, K.le.trans(1n+x, Nat.add(959n, w), Nat.add(960n, w), h, K.le.right(1n, Nat.add(959n, w))))}
    case Inr{h} Inl{k}:
      Inr{Inl{(K.le.trans(start, Nat.add(Nat.sub(start, Nat.add(959n, w)), Nat.add(959n, w)), x, up(start, Nat.add(959n, w)), h), k)}}
    case Inr{h} Inr{k}:
      Inr{Inr{K.le.trans(old, Nat.add(Nat.sub(old, room), room), x, up(old, room), k)}}

def one.no(+x: Nat, +one: Gc.Le(1n, x), +h: Gc.Le(1n+x, 1n)) -> Empty:
  K.ff(Empty, K.le.trans(2n, 1n+x, 1n, one, h))

def first.le(+w: Nat, +x: Nat, +four: Gc.Le(4n, w), +one: Gc.Le(1n, x), h: Gc.Alt(Gc.Le(1n+x, 1n), Gc.Le(Nat.add(3n+Nat.sub(w, 4n), 1n), x))) -> Gc.Le(w, x):
  match h:
    case Inl{g}:
      Empty.absurd(Gc.Le(w, x), one.no(x, one, g))
    case Inr{+g}:
      +d = Nat.sub(w, 4n)
      +e = {K.le.sub(4n, w, four) : {Nat.add(4n, d) == w : Nat}}
      +l = {(%e : Gc.Le(_, Nat.add(4n, d)); K.le.refl(Nat.add(4n, d))) : Gc.Le(w, Nat.add(4n, d))}
      Li.lin([w, d, x], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}, Li.Ex.k{1n}}, Li.Ex.v{2n}}], Li.Ex.v{0n}, Li.Ex.v{2n}, {==}, (l, (g, {==})))

def end.le(+n9: Nat, +hi: Nat, +x: Nat, +big: Gc.Le(x, n9), h: Gc.Alt(Gc.Le(1n+x, hi), Gc.Le(Nat.add(1n+n9, hi), x))) -> Gc.Le(1n+x, hi):
  match h:
    case Inl{g}:
      g
    case Inr{+g}:
      K.ff(Gc.Le(1n+x, hi), Li.lin([n9, hi, x], [Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{0n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.k{1n}, Li.Ex.k{0n}, {==}, (big, (g, {==}))))

# a word that the rule does not shut is before the end of the piece, and in one of the lane's places
def Found(+y: Rt.Layout, +q: R.Places, +w: Nat, +max: Nat, +x: Nat) -> Data:
  match q:
    case R.Places{+start, +lim, +old}:
      Gc.And(Gc.Le(1n+x, Nat.mul(max, Nt.Page.words())), Places(w, start, Nat.add(Rt.Layout.spare(y), lim), old, x))

def found(+n9: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +old: Nat, +w: Nat, +kk: Spots(), +max: Nat, +x: Nat, +four: Gc.Le(4n, w), +big: Gc.Le(x, n9), +one: Gc.Le(1n, x), h: No(Ck.In(Gv9.Off(Hk.Wd(y, R.Places{start, lim, old}, w, kk, max, n9)), x))) -> Found(y, R.Places{start, lim, old}, w, max, x):
  +room = Nat.add(Rt.Layout.spare(y), lim)
  +hi = Nat.mul(max, Nt.Page.words())
  +ps = {Kp.app(Hk.First(R.Places{start, lim, old}, w), Hk.Shut(y, R.Places{start, lim, old}, kk)) : Spots()}
  +r2 = Ck.In(Con{Ck.Span{hi, 1n+n9}, Os.Spans.of(ps)}, x)
  +h1 = {out(1n, 3n+Nat.sub(w, 4n), x, r2, h) : Gc.And(Gc.Alt(Gc.Le(1n+x, 1n), Gc.Le(Nat.add(3n+Nat.sub(w, 4n), 1n), x)), No(r2))}
  +h2 = {out(hi, 1n+n9, x, Os.In(ps, x), L.snd(Gc.Alt(Gc.Le(1n+x, 1n), Gc.Le(Nat.add(3n+Nat.sub(w, 4n), 1n), x)), No(r2), h1)) : Gc.And(Gc.Alt(Gc.Le(1n+x, hi), Gc.Le(Nat.add(1n+n9, hi), x)), No(Os.In(ps, x)))}
  +h3 = {gap.out(Nat.sub(start, Nat.add(959n, w)), Nat.add(959n, w), Hk.Shut(y, R.Places{start, lim, old}, kk), x, L.snd(Gc.Alt(Gc.Le(1n+x, hi), Gc.Le(Nat.add(1n+n9, hi), x)), No(Os.In(ps, x)), h2)) :
    Gc.And(Gc.Alt(Gc.Le(1n+x, Nat.add(959n, w)), Gc.Le(Nat.add(Nat.sub(start, Nat.add(959n, w)), Nat.add(959n, w)), x)), No(Os.In(Hk.Shut(y, R.Places{start, lim, old}, kk), x)))}
  +h4 = {gap.out(Nat.sub(old, room), room, kk, x, L.snd(Gc.Alt(Gc.Le(1n+x, Nat.add(959n, w)), Gc.Le(Nat.add(Nat.sub(start, Nat.add(959n, w)), Nat.add(959n, w)), x)), No(Os.In(Hk.Shut(y, R.Places{start, lim, old}, kk), x)), h3)) :
    Gc.And(Gc.Alt(Gc.Le(1n+x, room), Gc.Le(Nat.add(Nat.sub(old, room), room), x)), No(Os.In(kk, x)))}
  (end.le(n9, hi, x, big, L.fst(Gc.Alt(Gc.Le(1n+x, hi), Gc.Le(Nat.add(1n+n9, hi), x)), No(Os.In(ps, x)), h2)),
    places(w, start, room, old, x, first.le(w, x, four, one, L.fst(Gc.Alt(Gc.Le(1n+x, 1n), Gc.Le(Nat.add(3n+Nat.sub(w, 4n), 1n), x)), No(r2), h1)),
      L.fst(Gc.Alt(Gc.Le(1n+x, Nat.add(959n, w)), Gc.Le(Nat.add(Nat.sub(start, Nat.add(959n, w)), Nat.add(959n, w)), x)), No(Os.In(Hk.Shut(y, R.Places{start, lim, old}, kk), x)), h3),
      L.fst(Gc.Alt(Gc.Le(1n+x, room), Gc.Le(Nat.add(Nat.sub(old, room), room), x)), No(Os.In(kk, x)), h4)))

# What the rule does not say
# --------------------------

# a helper never stores the word 0, the result of a turn
def Stores(wr: Bool, +i: U32) -> Data:
  match wr:
    case True{}:
      Gc.Le(1n, Mo.Word.of(i))
    case False{}:
      Unit

def Rest.one(l: Nat, t: T.Touch, +w: Mm.Buffers) -> Data:
  match l t:
    case 0n T.Touch{_, +b, +i}:
      Gc.Alt({b == 0 : U32}, Gc.Alt({b == 3 : U32}, Gc.Alt({b == 2 : U32}, Gc.And({b == 1 : U32}, Hp.Ex(U32, n => Gc.And({W.Size(w, 1) == Some{n} : Maybe<&2, U32>}, Gc.Le(1n+U32.to_nat(i), U32.to_nat(n))))))))
    case 1n+_ T.Touch{wr, +b, +i}:
      Gc.Alt({b == 0 : U32}, Gc.Alt({b == 3 : U32}, Gc.And({b == 1 : U32}, Stores(wr, i))))

def Rest(ts: T.Touches(), +l: Nat, +w: Mm.Buffers) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{t, rest}:
      Gc.And(Rest.one(l, t, w), Rest(rest, l, w))

def Space.end(s: S.Space) -> Nat:
  match s:
    case S.Space{_, _, _, _, r, _}:
      Gc.Regs.end(r)

# the piece of a helper does not go past its space: its last word is before the end
def Piece(l: Nat, +max: Nat, +s: S.Space) -> Data:
  match l:
    case 0n:
      Unit
    case 1n+_:
      Gc.Le(Nat.mul(max, Nt.Page.words()), Space.end(s))

# Which place of the lane
# -----------------------

def half.le(+p: Nat, +da: Nat, +n: Nat, +x: Nat, +d: Nat, +h0: Gc.Le(Nat.add(da, p), x), +h1: Gc.Le(1n+x, n), +h2: Gc.Le(n, Nat.add(da, d))) -> Gc.Le(1n+p, d):
  Li.lin([p, da, n, x, d], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{0n}}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}],
    Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{4n}, {==}, (h0, (h1, (h2, {==}))))

def eq.le(+a: Nat, +b: Nat, e: {a == b : Nat}) -> Gc.Le(a, b):
  %e : Gc.Le(a, _)
  K.le.refl(a)

# the half i is one of those from da on, up to n
def half(+n: Nat, +da: Nat, +i: U32, +lo: Gc.Le(da, U32.to_nat(i)), +hi: Gc.Le(1n+U32.to_nat(i), n)) -> Wt.Among(Nat.sub(n, da), da, i):
  +x = {U32.to_nat(i) : Nat}
  +p = Nat.sub(x, da)
  +d = Nat.sub(n, da)
  +e = {K.le.sub(da, x, lo) : {Nat.add(da, p) == x : Nat}}
  +ln = {K.le.trans(da, x, n, lo, K.le.trans(x, 1n+x, n, K.le.succ(x, x, K.le.refl(x)), hi)) : Gc.Le(da, n)}
  +f = {K.le.sub(da, n, ln) : {Nat.add(da, d) == n : Nat}}
  (p, (half.le(p, da, n, x, d, eq.le(Nat.add(da, p), x, e), hi, eq.le(n, Nat.add(da, d), Equal.sym(Nat, Nat.add(da, d), n, f))),
    Equal.trans(U32, i, Gr.U(x), Gr.U(Nat.add(da, p)), Equal.sym(U32, Gr.U(x), i, Ar.as.nat(i)), Equal.cong(Nat, U32, z => Gr.U(z), x, Nat.add(da, p), Equal.sym(Nat, Nat.add(da, p), x, e)))))

def base.sub(+w: Nat, +base: Nat, +e: {Nat.add(w, S.Watch.words()) == base : Nat}) -> {Nat.sub(base, S.Watch.words()) == w : Nat}:
  %e : {Nat.sub(_, S.Watch.words()) == w : Nat}
  %K.add.comm(S.Watch.words(), w) : {Nat.sub(_, S.Watch.words()) == w : Nat}
  K.sub.add(S.Watch.words(), w)

# the lane's places, in the words of Wt.Own
def Mine(+l: Nat, +y: Rt.Layout, +ks: Spots(), +s: S.Space, +w: Mm.Buffers, +i: U32) -> Data:
  Gc.Alt(Gc.Alt(Wt.Spot(Con{Se.Bottom(), ks}, i), Wt.Spot(S.Space.spans(y, s), i)), Wt.First(l, s, w, 1, i))

# the first lane stays in the buffer
def Inner(l: Nat, +w: Mm.Buffers, +i: U32) -> Data:
  match l:
    case 0n:
      Hp.Ex(U32, n => Gc.And({W.Size(w, 1) == Some{n} : Maybe<&2, U32>}, Gc.Le(1n+U32.to_nat(i), U32.to_nat(n))))
    case 1n+_:
      Unit

def last(l: Nat, +y: Rt.Layout, +ks: Spots(), +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +ly: S.Lay, +max: Nat, +w: Mm.Buffers, +i: U32, +lo: Gc.Le(old, Mo.Word.of(i)), +hi: Gc.Le(1n+Mo.Word.of(i), Nat.mul(max, Nt.Page.words())), pc: Piece(l, max, S.Space{start, lim, base, old, r, ly}), sz: Inner(l, w, i)) -> Mine(l, y, ks, S.Space{start, lim, base, old, r, ly}, w, i):
  match l pc sz:
    case 0n _ Tuple{+n, Tuple{+e, +h}}:
      Inr{Inr{({==}, Inr{(n, (e, half(U32.to_nat(n), Nat.double(old), i, K.le.trans(Nat.double(old), Nat.double(Mo.Word.of(i)), U32.to_nat(i), Ma.double.le(old, Mo.Word.of(i), lo), low(i)), h)))})}}
    case 1n+_ +pe _:
      +end = Gc.Regs.end(r)
      +d = Nat.add(Nat.sub(end, old), old)
      Inl{Inr{Inr{Inr{Inl{among(Nat.sub(end, old), old, i, lo, K.le.trans(1n+Mo.Word.of(i), Nat.mul(max, Nt.Page.words()), d, hi, K.le.trans(Nat.mul(max, Nt.Page.words()), end, d, pe, up(end, old))))}}}}}

# a word of the watched frames, which begin at p
def watched(+l: Nat, +y: Rt.Layout, +ks: Spots(), +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +ly: S.Lay, +p: Nat, +w: Mm.Buffers, +i: U32, +eb: {Nat.add(p, S.Watch.words()) == base : Nat}, +lo: Gc.Le(p, Mo.Word.of(i)), +hi: Gc.Le(1n+Mo.Word.of(i), Nat.add(960n, p))) -> Mine(l, y, ks, S.Space{start, lim, base, old, r, ly}, w, i):
  Inl{Inr{Inl{(%Equal.sym(Nat, Nat.sub(base, S.Watch.words()), p, base.sub(p, base, eb)) : Wt.Among(Nat.double(S.Watch.words()), Nat.double(_), i); among(S.Watch.words(), p, i, lo, hi))}}}

def mine(+l: Nat, +y: Rt.Layout, +ks: Spots(), +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +ly: S.Lay, +max: Nat, +p: Nat, +w: Mm.Buffers, +i: U32, +eb: {Nat.add(p, S.Watch.words()) == base : Nat}, pc: Piece(l, max, S.Space{start, lim, base, old, r, ly}), sz: Inner(l, w, i), h: Found(y, R.Places{start, lim, old}, p, max, Mo.Word.of(i))) ->
  Mine(l, y, ks, S.Space{start, lim, base, old, r, ly}, w, i):
  match h:
    case Tuple{_, Inl{Tuple{+lo, +up0}}}:
      watched(l, y, ks, start, lim, base, old, r, ly, p, w, i, eb, lo, up0)
    case Tuple{_, Inr{Inl{Tuple{+lo, +h1}}}}:
      +room = Nat.add(Rt.Layout.spare(y), lim)
      Inl{Inr{Inr{Inl{among(Nat.sub(room, start), start, i, lo, K.le.trans(1n+Mo.Word.of(i), room, Nat.add(Nat.sub(room, start), start), h1, up(room, start)))}}}}
    case Tuple{+hi, Inr{Inr{+lo}}}:
      last(l, y, ks, start, lim, base, old, r, ly, max, w, i, lo, hi, pc, sz)

# One touch of the memory
# -----------------------

def not.no(b: Bool, h: Yes(Bool.not(b))) -> No(b):
  match b h:
    case True{} h:
      K.ff(No(True{}), h)
    case False{} _:
      {==}

# the last word of the watched frames
def Capped(+own9: Gv9.Wide, +x: Nat) -> Data:
  Gc.And(Gc.Le(Lw9.Low.cap(Gv9.low(own9)), x), Gc.Le(x, Lw9.Low.cap(Gv9.low(own9))))

# what the rule says of the word x: the lane sees it all the same, or it is not shut
def Said(+l: Nat, +own9: Gv9.Wide, +kk: Spots(), +x: Nat) -> Data:
  Gc.Alt(Gc.Alt(Yes(Os.In(Os.Shown(kk), x)), Capped(own9, x)), Gc.And(Gc.Alt(Gc.Le(1n, x), {l == 0n : Nat}), No(Ck.In(Gv9.Off(own9), x))))

def zero.or(l: Nat, wr: Bool, +i: U32, h: Gc.Alt({l == 0n : Nat}, Stores(wr, i)), g: {wr == True{} : Bool}) -> Gc.Alt(Gc.Le(1n, Mo.Word.of(i)), {l == 0n : Nat}):
  match wr h g:
    case _ Inl{e} _:
      Inr{e}
    case True{} Inr{s} _:
      Inl{s}
    case False{} Inr{_} g:
      K.ff(Gc.Alt(Gc.Le(1n, Mo.Word.of(i)), {l == 0n : Nat}), g)

def said.seen(+l: Nat, +y: Rt.Layout, +q: R.Places, +w: Nat, +kk: Spots(), +max: Nat, +n9: Nat, +x: Nat, h: Gc.Alt(Yes(Nat.is_le(Nat.add(959n, w), x) && Nat.is_lt(x, Nat.add(960n, w))), Yes(Ck.In(Os.Spans.of(Os.Shown(kk)), x)))) -> Said(l, Hk.Wd(y, q, w, kk, max, n9), kk, x):
  match h:
    case Inl{+e}:
      Inl{Inr{(K.and.l(Nat.is_le(Nat.add(959n, w), x), Nat.is_lt(x, Nat.add(960n, w)), e), K.lt.le(x, Nat.add(960n, w), K.and.r(Nat.is_le(Nat.add(959n, w), x), Nat.is_lt(x, Nat.add(960n, w)), e)))}}
    case Inr{e}:
      Inl{Inl{e}}

def said.load(+l: Nat, +y: Rt.Layout, +q: R.Places, +w: Nat, +kk: Spots(), +max: Nat, +n9: Nat, +x: Nat, h: Gc.Alt(Yes(Nat.is_le(0n, x) && (Nat.is_le(1n, x) && Bool.not(Ck.In(Gv9.Off(Hk.Wd(y, q, w, kk, max, n9)), x)))), Yes(Ck.In(Con{Ck.Span{Nat.add(959n, w), 1n}, Os.Spans.of(Os.Shown(kk))}, x)))) -> Said(l, Hk.Wd(y, q, w, kk, max, n9), kk, x):
  match h:
    case Inr{e}:
      said.seen(l, y, q, w, kk, max, n9, x, or.of(Nat.is_le(Nat.add(959n, w), x) && Nat.is_lt(x, Nat.add(960n, w)), Ck.In(Os.Spans.of(Os.Shown(kk)), x), e))
    case Inl{+e}:
      +b = Bool.not(Ck.In(Gv9.Off(Hk.Wd(y, q, w, kk, max, n9)), x))
      +f = {K.and.r(Nat.is_le(0n, x), Nat.is_le(1n, x) && b, e) : Yes(Nat.is_le(1n, x) && b)}
      Inr{(Inl{K.and.l(Nat.is_le(1n, x), b, f)}, not.no(Ck.In(Gv9.Off(Hk.Wd(y, q, w, kk, max, n9)), x), K.and.r(Nat.is_le(1n, x), b, f)))}

def said(wr: Bool, +l: Nat, +y: Rt.Layout, +q: R.Places, +w: Nat, +kk: Spots(), +max: Nat, +n9: Nat, +i: U32, st: Gc.Alt({l == 0n : Nat}, Stores(wr, i)), h: Yes(Mo.Touch.may(Gv9.rule(Hk.Wd(y, q, w, kk, max, n9)), T.Touch{wr, 1, i}))) -> Said(l, Hk.Wd(y, q, w, kk, max, n9), kk, Mo.Word.of(i)):
  match wr st h:
    case False{} _ h:
      +x = Mo.Word.of(i)
      said.load(l, y, q, w, kk, max, n9, x, or.of(Nat.is_le(0n, x) && (Nat.is_le(1n, x) && Bool.not(Ck.In(Gv9.Off(Hk.Wd(y, q, w, kk, max, n9)), x))), Ck.In(Con{Ck.Span{Nat.add(959n, w), 1n}, Os.Spans.of(Os.Shown(kk))}, x), h))
    case True{} st +h:
      +x = Mo.Word.of(i)
      +b = Ck.In(Gv9.Off(Hk.Wd(y, q, w, kk, max, n9)), x)
      Inr{(zero.or(l, True{}, i, st, {==}), not.no(b, K.and.l(Bool.not(b), True{}, K.and.r(Nat.is_le(0n, x), Bool.not(b) && True{}, h))))}

# the word 0 of the first lane
def zero.mine(l: Nat, +y: Rt.Layout, +ks: Spots(), +s: S.Space, +w: Mm.Buffers, +i: U32, e: {l == 0n : Nat}, +h: Gc.Le(1n+Mo.Word.of(i), 1n)) -> Mine(l, y, ks, s, w, i):
  match l s e:
    case 0n S.Space{_, _, _, _, _, _} _:
      Inr{Inr{({==}, Inl{among(2n, 0n, i, K.le.of_zero(Mo.Word.of(i)), K.le.trans(1n+Mo.Word.of(i), 1n, 2n, h, {==}))})}}
    case 1n++p +s0 e:
      K.zero.succ(Mine(1n+p, y, ks, s0, w, i), p, Equal.sym(Nat, 1n+p, 0n, e))

def own.case(+l: Nat, +y: Rt.Layout, +ks: Spots(), +kk: Spots(), +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +ly: S.Lay, +max: Nat, +n9: Nat, +p: Nat, +w: Mm.Buffers, +i: U32, +big: Gc.Le(Hs.Word.count(), n9), +four: Gc.Le(4n, p), +eb: {Nat.add(p, S.Watch.words()) == base : Nat}, pc: Piece(l, max, S.Space{start, lim, base, old, r, ly}), sz: Inner(l, w, i), +no: No(Ck.In(Gv9.Off(Hk.Wd(y, R.Places{start, lim, old}, p, kk, max, n9)), Mo.Word.of(i))),
  o: Gc.Alt(Gc.Le(1n, Mo.Word.of(i)), Gc.And({l == 0n : Nat}, Gc.Le(1n+Mo.Word.of(i), 1n)))) -> Mine(l, y, ks, S.Space{start, lim, base, old, r, ly}, w, i):
  match o:
    case Inl{+one}:
      mine(l, y, ks, start, lim, base, old, r, ly, max, p, w, i, eb, pc, sz, found(n9, y, start, lim, old, p, kk, max, Mo.Word.of(i), four, K.le.trans(Mo.Word.of(i), Hs.Word.count(), n9, few(i), big), one, no))
    case Inr{Tuple{+e, +z}}:
      zero.mine(l, y, ks, S.Space{start, lim, base, old, r, ly}, w, i, e, z)

def one.or(+l: Nat, +x: Nat, h: Gc.Alt(Gc.Le(1n, x), {l == 0n : Nat}), g: Gc.Alt(Gc.Le(1n, x), Gc.Le(1n+x, 1n))) -> Gc.Alt(Gc.Le(1n, x), Gc.And({l == 0n : Nat}, Gc.Le(1n+x, 1n))):
  match h g:
    case Inl{e} _:
      Inl{e}
    case Inr{_} Inl{e}:
      Inl{e}
    case Inr{e} Inr{z}:
      Inr{(e, z)}

# The shown cells of the lane, as the rule has them
# -------------------------------------------------

def spot.app(as: Spots(), +i: U32, h: Wt.Spot(List.append(&2, Gc.Spot, as, Nil{}), i)) -> Wt.Spot(as, i):
  match as h:
    case Nil{} no:
      no
    case Con{Gc.Spot{_, _}, _} Inl{a}:
      Inl{a}
    case Con{Gc.Spot{_, _}, rest} Inr{b}:
      Inr{spot.app(rest, i, b)}

def spot.words(ps: Spots(), +i: U32, h: Wt.Spot(Bl.Some.words(ps), i)) -> Wt.Spot(ps, i):
  match ps h:
    case Nil{} no:
      no
    case Con{Gc.Spot{_, 0n}, rest} h:
      Inr{spot.words(rest, i, h)}
    case Con{Gc.Spot{_, 1n+_}, _} Inl{a}:
      Inl{a}
    case Con{Gc.Spot{_, 1n+_}, rest} Inr{b}:
      Inr{spot.words(rest, i, b)}

def less.mine(l: Nat, +y: Rt.Layout, +m: Words(), +ks: Spots(), +s: S.Space) -> {N.Lane.apart(l, y, Ht.Thin(l, m, ks, s)) == List.append(&2, Gc.Spot, ks, Nil{}) : Spots()}:
  match l:
    case 0n:
      {==}
    case 1n+_:
      {==}

def shown(+l: Nat, +y: Rt.Layout, +m: Words(), +ks: Spots(), +s: S.Space, +i: U32, h: Wt.Spot(Con{Gc.Spot{Rt.Bottom.frame(), 2n}, Bl.Some.words(N.Lane.apart(l, y, Ht.Thin(l, m, ks, s)))}, i)) -> Wt.Spot(Con{Se.Bottom(), ks}, i):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{b}:
      Inr{spot.app(ks, i, (%less.mine(l, y, m, ks, s) : Wt.Spot(_, i); spot.words(N.Lane.apart(l, y, Ht.Thin(l, m, ks, s)), i, b)))}

def own.said(+l: Nat, +y: Rt.Layout, +m: Words(), +ks: Spots(), +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +ly: S.Lay, +max: Nat, +n9: Nat, +p: Nat, +w: Mm.Buffers, +i: U32, +big: Gc.Le(Hs.Word.count(), n9), +four: Gc.Le(4n, p), +eb: {Nat.add(p, S.Watch.words()) == base : Nat}, pc: Piece(l, max, S.Space{start, lim, base, old, r, ly}), sz: Inner(l, w, i),
  h: Said(l, Hk.Wd(y, R.Places{start, lim, old}, p, Bl.Some.words(N.Lane.apart(l, y, Ht.Thin(l, m, ks, S.Space{start, lim, base, old, r, ly}))), max, n9), Bl.Some.words(N.Lane.apart(l, y, Ht.Thin(l, m, ks, S.Space{start, lim, base, old, r, ly}))), Mo.Word.of(i))) -> Mine(l, y, ks, S.Space{start, lim, base, old, r, ly}, w, i):
  match h:
    case Inl{Inr{Tuple{+lo, +hi}}}:
      watched(l, y, ks, start, lim, base, old, r, ly, p, w, i, eb, K.le.trans(p, Nat.add(959n, p), Mo.Word.of(i), K.le.right(959n, p), lo), hi)
    case Inl{Inl{e}}:
      Inl{Inl{shown(l, y, m, ks, S.Space{start, lim, base, old, r, ly}, i, spot(Os.Shown(Bl.Some.words(N.Lane.apart(l, y, Ht.Thin(l, m, ks, S.Space{start, lim, base, old, r, ly})))), i, e))}}
    case Inr{Tuple{o, +no}}:
      own.case(l, y, ks, Bl.Some.words(N.Lane.apart(l, y, Ht.Thin(l, m, ks, S.Space{start, lim, base, old, r, ly}))), start, lim, base, old, r, ly, max, n9, p, w, i, big, four, eb, pc, sz, no, one.or(l, Mo.Word.of(i), o, M.le.or(1n, Mo.Word.of(i))))

# All touches
# -----------

# where the list of the watched frames begins
def Where.list(p: Bl.Where) -> Nat:
  match p:
    case Bl.Where{_, _, _, w, _, _}:
      w

def Owned(+l: Nat, +y: Rt.Layout, +ks: Spots(), +s: S.Space, +two: Nat, +w: Mm.Buffers, +b: U32, +i: U32) -> Data:
  Gc.Alt({b == 0 : U32}, Wt.Own(l, y, ks, s, two, False{}, w, b, i))

def owned(+l: Nat, +y: Rt.Layout, +ks: Spots(), +s: S.Space, +two: Nat, +w: Mm.Buffers, +i: U32, h: Mine(l, y, ks, s, w, i)) -> Owned(l, y, ks, s, two, w, 1, i):
  match h:
    case Inl{a}:
      Inr{Inr{Inr{Inl{({==}, a)}}}}
    case Inr{f}:
      Inr{Inr{Inr{Inr{f}}}}

# what Rest says of a touch, sorted
def Sorted(+l: Nat, +wr: Bool, +b: U32, +i: U32, +w: Mm.Buffers) -> Data:
  Gc.Alt({b == 0 : U32}, Gc.Alt({b == 3 : U32}, Gc.Alt(Gc.And({l == 0n : Nat}, {b == 2 : U32}), Gc.And({b == 1 : U32}, Gc.And(Gc.Alt({l == 0n : Nat}, Stores(wr, i)), Inner(l, w, i))))))

def sorted(l: Nat, +wr: Bool, +b: U32, +i: U32, +w: Mm.Buffers, h: Rest.one(l, T.Touch{wr, b, i}, w)) -> Sorted(l, wr, b, i, w):
  match l h:
    case _ Inl{e}:
      Inl{e}
    case _ Inr{Inl{e}}:
      Inr{Inl{e}}
    case 0n Inr{Inr{Inl{e}}}:
      Inr{Inr{Inl{({==}, e)}}}
    case 0n Inr{Inr{Inr{Tuple{e, n}}}}:
      Inr{Inr{Inr{(e, (Inl{{==}}, n))}}}
    case 1n+_ Inr{Inr{Tuple{e, s}}}:
      Inr{Inr{Inr{(e, (Inr{s}, Unit{}))}}}

# the arrays are the first lane's
def arrays(l: Nat, +y: Rt.Layout, +ks: Spots(), s: S.Space, +two: Nat, +w: Mm.Buffers, +i: U32, e: {l == 0n : Nat}) -> Owned(l, y, ks, s, two, w, 2, i):
  match l s e:
    case 0n S.Space{_, _, _, _, _, _} _:
      Inr{Inr{Inr{Inr{Inl{{==}}}}}}
    case 1n++p +s0 e:
      K.zero.succ(Owned(1n+p, y, ks, s0, two, w, 2, i), p, Equal.sym(Nat, 1n+p, 0n, e))

def own.one(+l: Nat, +y: Rt.Layout, +m: Words(), +ks: Spots(), +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +ly: S.Lay, +max: Nat, +n9: Nat, +p: Nat, +two: Nat, +w: Mm.Buffers, +wr: Bool, +b: U32, +i: U32, +big: Gc.Le(Hs.Word.count(), n9), +four: Gc.Le(4n, p), +eb: {Nat.add(p, S.Watch.words()) == base : Nat}, pc: Piece(l, max, S.Space{start, lim, base, old, r, ly}),
  may: Yes(Mo.Touch.may(Gv9.rule(Hk.Wd(y, R.Places{start, lim, old}, p, Bl.Some.words(N.Lane.apart(l, y, Ht.Thin(l, m, ks, S.Space{start, lim, base, old, r, ly}))), max, n9)), T.Touch{wr, b, i})), h: Sorted(l, wr, b, i, w)) -> Owned(l, y, ks, S.Space{start, lim, base, old, r, ly}, two, w, b, i):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Inl{e}}:
      Inr{Inl{e}}
    case Inr{Inr{Inl{Tuple{z, +e}}}}:
      %Equal.sym(U32, b, 2, e) : Owned(l, y, ks, S.Space{start, lim, base, old, r, ly}, two, w, _, i)
      arrays(l, y, ks, S.Space{start, lim, base, old, r, ly}, two, w, i, z)
    case Inr{Inr{Inr{Tuple{+e, Tuple{st, sz}}}}}:
      +s = {S.Space{start, lim, base, old, r, ly} : S.Space}
      +kk = {Bl.Some.words(N.Lane.apart(l, y, Ht.Thin(l, m, ks, s))) : Spots()}
      %Equal.sym(U32, b, 1, e) : Owned(l, y, ks, s, two, w, _, i)
      owned(l, y, ks, s, two, w, i, own.said(l, y, m, ks, start, lim, base, old, r, ly, max, n9, p, w, i, big, four, eb, pc, sz, said(wr, l, y, R.Places{start, lim, old}, p, kk, max, n9, i, st, (%e : Yes(Mo.Touch.may(Gv9.rule(Hk.Wd(y, R.Places{start, lim, old}, p, kk, max, n9)), T.Touch{wr, _, i})); may))))

def own.all(ts: T.Touches(), +l: Nat, +y: Rt.Layout, +m: Words(), +ks: Spots(), +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +ly: S.Lay, +max: Nat, +n9: Nat, +p: Nat, +two: Nat, +w: Mm.Buffers, +big: Gc.Le(Hs.Word.count(), n9), +four: Gc.Le(4n, p), +eb: {Nat.add(p, S.Watch.words()) == base : Nat}, +pc: Piece(l, max, S.Space{start, lim, base, old, r, ly}),
  may: Yes(Mo.Touches.may(Gv9.rule(Hk.Wd(y, R.Places{start, lim, old}, p, Bl.Some.words(N.Lane.apart(l, y, Ht.Thin(l, m, ks, S.Space{start, lim, base, old, r, ly}))), max, n9)), ts)), h: Rest(ts, l, w)) -> Wr.Cells.own(ts, l, y, ks, S.Space{start, lim, base, old, r, ly}, two, w):
  match ts may h:
    case Nil{} _ _:
      Unit{}
    case Con{T.Touch{+wr, +b, +i}, +rest} +may Tuple{a, more}:
      +zo = Gv9.rule(Hk.Wd(y, R.Places{start, lim, old}, p, Bl.Some.words(N.Lane.apart(l, y, Ht.Thin(l, m, ks, S.Space{start, lim, base, old, r, ly}))), max, n9))
      (own.one(l, y, m, ks, start, lim, base, old, r, ly, max, n9, p, two, w, wr, b, i, big, four, eb, pc, K.and.l(Mo.Touch.may(zo, T.Touch{wr, b, i}), Mo.Touches.may(zo, rest), may), sorted(l, wr, b, i, w, a)),
        own.all(rest, l, y, m, ks, start, lim, base, old, r, ly, max, n9, p, two, w, big, four, eb, pc, K.and.r(Mo.Touch.may(zo, T.Touch{wr, b, i}), Mo.Touches.may(zo, rest), may), more))

# LEMMA. ts: what a turn touches, in the cells of the lane at its call. Hs.Word.count() is 2^32, and no word of the memory has a greater number
def own(+n9: Nat, +l: Nat, +y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, p: Bl.Where, +m: Words(), +ks: Spots(), s: S.Space, +two: Nat, +w: Mm.Buffers, +ts: T.Touches(), +big: Gc.Le(Hs.Word.count(), n9), wh: Bl.Where.is(l, y, Ht.Thin(l, m, ks, s), s, p), pc: Piece(l, max, s), four: Gc.Le(4n, Where.list(p)),
  may: Yes(Mo.Touches.may(Kr.Rule(n9, Ss.Fix{y, lq, max, st, ps}, p), ts)), h: Rest(ts, l, w)) -> Wr.Cells.own(ts, l, y, ks, s, two, w):
  match p s wh:
    case Bl.Where{+q, _, +kk, +x, _, _} S.Space{+start, +lim, +base, +old, +r, +ly} Tuple{+eq, Tuple{+ek, Tuple{+eb, _}}}:
      own.all(ts, l, y, m, ks, start, lim, base, old, r, ly, max, n9, x, two, w, big, four, eb, pc,
        (%ek : Yes(Mo.Touches.may(Gv9.rule(Hk.Wd(y, R.Places{start, lim, old}, x, _, max, n9)), ts)); (%eq : Yes(Mo.Touches.may(Gv9.rule(Hk.Wd(y, _, x, kk, max, n9)), ts)); may)), h)
