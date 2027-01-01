# Top behind the words of Show
# ============================
#
# The lane has shown its c entries and looks at the last of them: ran of ./lanes_more_top.bend behind shown of ./lanes_more_shown.bend.

import Base
import ./lanes_shows_again.bend as Ag
import ./lanes_shows_asked.bend as Ak
import ./lanes_atop.bend as At
import ../../Code/impl.bend as Cd
import ./lanes_enter_control.bend as Enc
import ./lanes_enter_numbers.bend as Enn
import ./lanes_first_saves.bend as Fsv
import ../../Machine/group.bend as G
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_known_on.bend as Ko
import ../../../../Shared/proofs/lin.bend as Li
import ../../Machine/proofs/lets.bend as Lt
import ./lanes_more_due.bend as Mdu
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_more_late.bend as Mla
import ../../Model/shared/memory.bend as Mm
import ./lanes_make_numbers.bend as Mn
import ./lanes_more_shown.bend as Msh
import ./lanes_more_sets.bend as Mss
import ./lanes_more_top.bend as Mto
import ./lanes_more_news.bend as Ne
import ./lanes_note_law.bend as Nl
import ../../Machine/proofs/park_words.bend as Pw
import ./lanes_records.bend as Rs
import ./lanes_saves_on.bend as So
import ../../Machine/proofs/stores.bend as St
import ./lanes_steps.bend as T
import ./lanes_topped.bend as Td2
import ../../Machine/proofs/top_twice.bend as Tw
import ../../Machine/proofs/writes.bend as W
import ./lanes_watch.bend as Wa

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

# the word of the last entry is in the slice
def last(+rl: U32, +p: Nat) -> {U32.add(rl, Gr.U(Nat.add(63n, Mn.T(1n, 1n+p)))) == Mto.last.at(rl, 1n+p) : U32}:
  %Equal.sym(U32, Gr.U(Nat.add(63n, Mn.T(1n, 1n+p))), U32.add(63, Gr.U(Mn.T(1n, 1n+p))), Gr.nat(63n, Mn.T(1n, 1n+p))) : {U32.add(rl, _) == Mto.last.at(rl, 1n+p) : U32}
  Equal.cong(U32, U32, z => U32.add(rl, U32.add(63, z)), Gr.U(Mn.T(1n, 1n+p)), U32.shln(Gr.U(1n+p), 1n), Equal.sym(U32, U32.shln(Gr.U(1n+p), 1n), Gr.U(Mn.T(1n, 1n+p)), Mn.left(1n, 1n+p)))

def most(+p: Nat, +h: Gc.Le(1n+p, 24n)) -> Gc.Le(Nat.add(64n, Nat.double(1n+p)), 112n):
  Li.le([p], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{24n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{24n}}], Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}}, Li.E.k{112n}, (h, (h, Unit{})), {==})

def low(+p: Nat, +h: Gc.Le(1n+p, 24n)) -> Gc.Le(1n+Nat.add(63n, Mn.T(1n, 1n+p)), 128n):
  K.le.trans(Nat.add(64n, Nat.double(1n+p)), 112n, 128n, most(p, h), {==})

# LEMMA
def lasts(c: Nat, +two: Nat, +v: Bs(), +s: So.Sized(two, v), +h: Gc.Le(c, 24n)) -> Mto.Lasts(c, v, Ko.Rel(two)):
  match c:
    case 0n:
      Unit{}
    case 1n+(+p):
      %last(Ko.Rel(two), p) : Mto.In0(v, _)
      Fsv.in.read(v, U32.add(Ko.Rel(two), Gr.U(Nat.add(63n, Mn.T(1n, 1n+p)))), So.link.at(two, v, Nat.add(63n, Mn.T(1n, 1n+p)), s, low(p, h)))

def sized(+cs: St.Stores(), +two: Nat, +v: Bs(), +t: St.There(cs, v), s: So.Sized(two, v)) -> So.Sized(two, St.After(cs, v)):
  (a, b) = s
  (a, Equal.trans(Mu(), W.Size(St.After(cs, v), 0), W.Size(v, 0), Some{Gr.U(Ko.Size(two))}, St.after.size(cs, v, 0, t), b))

def value(+m: Mu(), +x: U32, +h: Hp.Ex(U32, y => {m == Some{y} : Mu()}), e: {Pw.Val(m) == x : U32}) -> {m == Some{x} : Mu()}:
  (+y, +f) = h
  Equal.trans(Mu(), m, Some{y}, Some{x}, f, Equal.cong(U32, Mu(), z => Some{z}, y, x, Equal.trans(U32, y, Pw.Val(m), x, Equal.sym(U32, Pw.Val(m), y, Equal.cong(Mu(), U32, z => Pw.Val(z), m, Some{y}, f)), e)))

def base(+two: Nat, +v: Bs(), +bb: Nat, +s: So.Sized(two, v), +e: {Ak.Reg(v, 54) == Ne.Ba(bb) : U32}) -> {Me.Read(v, 0, G.Reg.base()) == Some{Cd.Low8(Nat.add(960n, bb))} : Mu()}:
  %Enn.low8(Nat.add(960n, bb)) : {Me.Read(v, 0, G.Reg.base()) == Some{_} : Mu()}
  value(Me.Read(v, 0, G.Reg.base()), Ne.Ba(bb), Fsv.in.read(v, 54, So.low.at(two, v, 54n, s, {==})), e)

# the variables where the lane looks
def Xs(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +ba: U32, +ent: U32) -> Vs():
  Ag.none(Lt.Puts(Mdu.Us(es, two, vs, v, hp, ba, ent), vs))

def Ts(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat) -> St.Stores():
  At.Cs(Xs(es, two, vs, v, hp, Ne.Ba(bb), Gr.U(c)), bb, c)

def Behind(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat) -> Data:
  Gc.And(Mto.Run(Xs(es, two, vs, v, hp, Ne.Ba(bb), Gr.U(c)), St.After(Mdu.Hs(es, two, vs, v, hp), v), c, Ts(es, two, vs, v, hp, bb, c)),
    Gc.And(St.There(Ts(es, two, vs, v, hp, bb, c), v), {St.Not(Ts(es, two, vs, v, hp, bb, c), 0, 0) == True{} : Bool}))

def wrote(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +lg: Nl.Long(bb, q)) -> St.There(Ts(es, two, vs, v, hp, bb, c), v):
  +xs = {Xs(es, two, vs, v, hp, Ne.Ba(bb), Gr.U(c)) : Vs()}
  %Equal.sym(St.Stores(), At.Cs(xs, bb, c), Td2.Cs(bb, c, At.Keep(xs)), At.cs(xs, bb, c)) : St.There(_, v)
  Td2.there(bb, c, At.Keep(xs), v, q, fq, pg, At.long(bb, q, lg))

def var(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +ba: U32, +ent: U32, +i: U32, +x: U32, +n: Mss.Dif(G.T(), i), +n0: Mss.Dif(G.U0(), i), +n1: Mss.Dif(G.Again(), i), +n2: Mss.Dif(G.Ripe(), i), +n3: Mss.Dif(G.Goes(), i), h: Tw.Is(vs, i, x)) -> Tw.Is(Xs(es, two, vs, v, hp, ba, ent), i, x):
  +p = Mdu.P(es, hp)
  Equal.trans(Mu(), Me.At(U32, Xs(es, two, vs, v, hp, ba, ent), i, 0), Me.At(U32, vs, i, 0), Some{x}, Mss.none(es, Ak.Limit(v), Mdu.Q(two, vs, v, p), ba, p, Mdu.Tp(v), Mdu.Nb(two, vs, v), ent, vs, i, n, n0, n1, n2, n3), h)

def same(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +ba: U32, +ent: U32, +i: U32, +n: Mss.Dif(G.T(), i), +n0: Mss.Dif(G.U0(), i), +n1: Mss.Dif(G.Again(), i), +n2: Mss.Dif(G.Ripe(), i), +n3: Mss.Dif(G.Goes(), i)) -> {T.D(Xs(es, two, vs, v, hp, ba, ent), i) == T.D(vs, i) : U32}:
  +p = Mdu.P(es, hp)
  Mss.none.def(es, Ak.Limit(v), Mdu.Q(two, vs, v, p), ba, p, Mdu.Tp(v), Mdu.Nb(two, vs, v), ent, vs, i, n, n0, n1, n2, n3)

# LEMMA
def behind(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +q: Nat, +sz: So.Sized(two, v), +rv: Lt.Room(vs), +hr: Tw.Is(vs, G.Rel(), Ko.Rel(two)), +he: Tw.Is(vs, G.Ent(), Gr.U(c)), +lc: Gc.Le(c, 24n), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +lg: Nl.Long(bb, q), +e54: {Ak.Reg(v, 54) == Ne.Ba(bb) : U32}, +sp: {T.D(vs, G.Spec()) == 0 : U32}, h: Msh.Words(es, two, vs, v, hp)) -> Behind(es, two, vs, v, hp, bb, c):
  (+t, (_, +n)) = h
  +hs = {Mdu.Hs(es, two, vs, v, hp) : St.Stores()}
  (Mto.ran(c, Xs(es, two, vs, v, hp, Ne.Ba(bb), Gr.U(c)), St.After(hs, v), Ko.Rel(two), bb, q, Mla.none.room(Lt.Puts(Mdu.Us(es, two, vs, v, hp, Ne.Ba(bb), Gr.U(c)), vs), Mss.room(Mdu.Us(es, two, vs, v, hp, Ne.Ba(bb), Gr.U(c)), vs, rv)), lc, fq, Enc.pages(hs, v, q, t, pg), lg,
      var(es, two, vs, v, hp, Ne.Ba(bb), Gr.U(c), G.Ent(), Gr.U(c), {==}, {==}, {==}, {==}, {==}, he), var(es, two, vs, v, hp, Ne.Ba(bb), Gr.U(c), G.Rel(), Ko.Rel(two), {==}, {==}, {==}, {==}, {==}, hr),
      Equal.trans(Mu(), Me.Read(St.After(hs, v), 0, G.Reg.base()), Me.Read(v, 0, G.Reg.base()), Some{Cd.Low8(Nat.add(960n, bb))}, St.kept(hs, v, 0, G.Reg.base(), t, n), base(two, v, bb, sz, e54)),
      Equal.trans(U32, T.D(Xs(es, two, vs, v, hp, Ne.Ba(bb), Gr.U(c)), G.Spec()), T.D(vs, G.Spec()), 0, same(es, two, vs, v, hp, Ne.Ba(bb), Gr.U(c), G.Spec(), {==}, {==}, {==}, {==}, {==}), sp), lasts(c, two, St.After(hs, v), sized(hs, two, v, t, sz), lc)),
    (wrote(es, two, vs, v, hp, bb, c, q, fq, pg, lg), {==}))
