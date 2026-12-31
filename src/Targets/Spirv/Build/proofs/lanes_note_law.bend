# The places of the watched frames, and the lists of them
# =======================================================
#
# For the laws of ./lanes_jumps.bend that change them: Note (./lanes_noted.bend), Back (./lanes_popped.bend) and Top (./lanes_atop.bend). The base of the lane is the word 960 + b:
# the frames are from the word 1 + b on.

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
import ./lanes_note_run.bend as Nr

# Places
# ------

# the word of the frame of the entry c
def Spot(+b: Nat, +c: Nat) -> Nat:
  1n+Nat.add(b, c)

def root(+b: Nat, +c: Nat) -> {Nr.At.root(Ls.At(Nat.add(960n, b)), Gr.U(c)) == Ls.At(Spot(b, c)) : U32}:
  %Equal.sym(U32, O.Left(Gr.U(c), 1n), Gr.U(Nat.double(c)), Fn.left(1n, c)) : {U32.sub(U32.add(Ls.At(Nat.add(960n, b)), _), 1918) == Ls.At(Spot(b, c)) : U32}
  %Equal.sym(U32, Ls.At(Nat.add(960n, b)), Gr.U(Nat.double(Nat.add(960n, b))), Ls.at.u(Nat.add(960n, b))) : {U32.sub(U32.add(_, Gr.U(Nat.double(c))), 1918) == Ls.At(Spot(b, c)) : U32}
  %Equal.sym(U32, Ls.At(Spot(b, c)), Gr.U(Nat.double(Spot(b, c))), Ls.at.u(Spot(b, c))) : {U32.sub(U32.add(Gr.U(Nat.double(Nat.add(960n, b))), Gr.U(Nat.double(c))), 1918) == _ : U32}
  Gr.eq([b, c], [], Gr.G.s{Gr.G.a{Gr.G.n{Li.E.d{Li.E.a{Li.E.k{960n}, Li.E.v{0n}}}}, Gr.G.n{Li.E.d{Li.E.v{1n}}}}, Gr.G.k{1918}}, Gr.G.n{Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}}}, {==})

# the word that says how many frames are watched
def count(+b: Nat) -> {U32.sub(Ls.At(Nat.add(960n, b)), 1920) == Ls.At(b) : U32}:
  %Equal.sym(U32, Ls.At(Nat.add(960n, b)), Gr.U(Nat.double(Nat.add(960n, b))), Ls.at.u(Nat.add(960n, b))) : {U32.sub(_, 1920) == Ls.At(b) : U32}
  %Equal.sym(U32, Ls.At(b), Gr.U(Nat.double(b)), Ls.at.u(b)) : {U32.sub(Gr.U(Nat.double(Nat.add(960n, b))), 1920) == _ : U32}
  Gr.eq([b], [], Gr.G.s{Gr.G.n{Li.E.d{Li.E.a{Li.E.k{960n}, Li.E.v{0n}}}}, Gr.G.k{1920}}, Gr.G.n{Li.E.d{Li.E.v{0n}}}, {==})

def count.root(+b: Nat) -> {Ls.At(b) == U32.sub(Ls.At(Spot(b, 0n)), 2) : U32}:
  %Equal.sym(U32, Ls.At(Spot(b, 0n)), Gr.U(Nat.double(Spot(b, 0n))), Ls.at.u(Spot(b, 0n))) : {Ls.At(b) == U32.sub(_, 2) : U32}
  %Equal.sym(U32, Ls.At(b), Gr.U(Nat.double(b)), Ls.at.u(b)) : {_ == U32.sub(Gr.U(Nat.double(Spot(b, 0n))), 2) : U32}
  Gr.eq([b], [], Gr.G.n{Li.E.d{Li.E.v{0n}}}, Gr.G.s{Gr.G.n{Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}}}, Gr.G.k{2}}, {==})

def next(+c: Nat) -> {U32.add(Gr.U(c), 1) == Gr.U(1n+c) : U32}:
  Gr.eq([c], [], Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{1}}, Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, {==})

# two words of 64 bits, i before j
def places(+i: Nat, +j: Nat, +fi: {N.fits(Nu.n31(), i) == True{} : Bool}, +fj: {N.fits(Nu.n31(), j) == True{} : Bool}, h: Gc.Le(1n+i, j)) -> {U32.is_eq(Ls.At(i), Ls.At(j)) == False{} : Bool}:
  %Equal.sym(U32, Ls.At(i), Gr.U(Nat.double(i)), Ls.at.u(i)) : {U32.is_eq(_, Ls.At(j)) == False{} : Bool}
  %Equal.sym(U32, Ls.At(j), Gr.U(Nat.double(j)), Ls.at.u(j)) : {U32.is_eq(Gr.U(Nat.double(i)), _) == False{} : Bool}
  Equal.trans(Bool, U32.is_eq(Gr.U(Nat.double(i)), Gr.U(Nat.double(j))), Nat.is_eq(Nat.double(i), Nat.double(j)), False{}, Fn.eq(Nat.double(i), Nat.double(j), Q.fits.double(i, Nu.n31(), fi), Q.fits.double(j, Nu.n31(), fj)),
    Equal.trans(Bool, Nat.is_eq(Nat.double(i), Nat.double(j)), Nat.is_eq(i, j), False{}, Ls.eq.dbl.dbl(i, j), K.lt.ne(i, j, K.le.lt(i, j, h))))

# How many there are
# ------------------

def few(+c: Nat, h: Gc.Le(c, 25n)) -> {N.fits(Nu.n32(), c) == True{} : Bool}:
  N.fits.le(Nu.n32(), c, 25n, h, {==})

def below(+c: Nat, +hc: Gc.Le(c, 24n), h: {U32.is_lt(Gr.U(c), G.Entries.most()) == True{} : Bool}) -> Gc.Le(1n+c, 24n):
  K.lt.le(c, 24n, Equal.trans(Bool, Nat.is_lt(c, 24n), U32.is_lt(Gr.U(c), Gr.U(24n)), True{}, Equal.sym(Bool, U32.is_lt(Gr.U(c), Gr.U(24n)), Nat.is_lt(c, 24n), Fn.lt(c, 24n, few(c, K.le.trans(c, 24n, 25n, hc, {==})), {==})), h))

# only a lane with fewer entries than all notes one
def free(+g: U32, +e: U32, +l: U32, +w: U32, +md: U32, q: {Nr.Notes(g, e, l, w, md) == True{} : Bool}) -> {U32.is_lt(e, G.Entries.most()) == True{} : Bool}:
  +n1 = U32.is_ne(l, w)
  +n2 = Bool.and(True{}, U32.is_lt(G.Mode.off(), md))
  +n3 = Bool.and(U32.is_lt(e, G.Entries.most()), True{})
  K.and.l(U32.is_lt(e, G.Entries.most()), True{}, K.and.r(n2, n3, K.and.r(n1, Bool.and(n2, n3), K.and.r(Nr.Flag(g), Bool.and(n1, Bool.and(n2, n3)), q))))

# The lists
# ---------

def snoc.len(xs: List<&2, S.Noted>, +z: S.Noted) -> {List.length(&2, S.Noted, List.append(&2, S.Noted, xs, [z])) == 1n+List.length(&2, S.Noted, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, S.Noted, List.append(&2, S.Noted, rest, [z])), 1n+List.length(&2, S.Noted, rest), snoc.len(rest, z))

def more(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +z: S.Noted) -> {J.Count(own, es, List.append(&2, S.Noted, xs, [z])) == 1n+J.Count(own, es, xs) : Nat}:
  %Equal.sym(Nat, List.length(&2, S.Noted, List.append(&2, S.Noted, xs, [z])), 1n+List.length(&2, S.Noted, xs), snoc.len(xs, z)) : {Nat.add(J.Offered(own, es), _) == 1n+J.Count(own, es, xs) : Nat}
  K.add.succ(J.Offered(own, es), List.length(&2, S.Noted, xs))

# the frames that are watched
def Watched(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>) -> List<&2, S.Frames()>:
  S.Watched.own(own, False{}, S.Watched.entries(es, S.Watched.noted(xs)))

def noted.app(xs: List<&2, S.Noted>, +f: Fl.Frame, +fs: S.Frames()) -> {S.Watched.noted(List.append(&2, S.Noted, xs, [S.Noted{f, fs}])) == List.append(&2, S.Frames(), S.Watched.noted(xs), [Con{f, fs}]) : List<&2, S.Frames()>}:
  match xs:
    case Nil{}:
      {==}
    case Con{S.Noted{+g, +gs}, +rest}:
      Equal.cong(List<&2, S.Frames()>, List<&2, S.Frames()>, x => Con{Con{g, gs}, x}, S.Watched.noted(List.append(&2, S.Noted, rest, [S.Noted{f, fs}])), List.append(&2, S.Frames(), S.Watched.noted(rest), [Con{f, fs}]), noted.app(rest, f, fs))

def entries.app(es: List<&2, S.Entry>, +as: List<&2, S.Frames()>, +fs: S.Frames()) -> {S.Watched.entries(es, List.append(&2, S.Frames(), as, [fs])) == List.append(&2, S.Frames(), S.Watched.entries(es, as), [fs]) : List<&2, S.Frames()>}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      Equal.cong(List<&2, S.Frames()>, List<&2, S.Frames()>, x => Con{S.Entry.watch(e), x}, S.Watched.entries(rest, List.append(&2, S.Frames(), as, [fs])), List.append(&2, S.Frames(), S.Watched.entries(rest, as), [fs]), entries.app(rest, as, fs))

def own.app(o: Maybe<&2, S.Own>, +as: List<&2, S.Frames()>, +fs: S.Frames()) -> {S.Watched.own(o, False{}, List.append(&2, S.Frames(), as, [fs])) == List.append(&2, S.Frames(), S.Watched.own(o, False{}, as), [fs]) : List<&2, S.Frames()>}:
  match o:
    case None{}:
      {==}
    case Some{S.Own{_, S.Offer{_, _}, _}}:
      {==}

def watched.app(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +f: Fl.Frame, +fs: S.Frames()) -> {Watched(own, es, List.append(&2, S.Noted, xs, [S.Noted{f, fs}])) == List.append(&2, S.Frames(), Watched(own, es, xs), [Con{f, fs}]) : List<&2, S.Frames()>}:
  +as = S.Watched.noted(xs)
  %Equal.sym(List<&2, S.Frames()>, S.Watched.noted(List.append(&2, S.Noted, xs, [S.Noted{f, fs}])), List.append(&2, S.Frames(), as, [Con{f, fs}]), noted.app(xs, f, fs)) : {S.Watched.own(own, False{}, S.Watched.entries(es, _)) == List.append(&2, S.Frames(), Watched(own, es, xs), [Con{f, fs}]) : List<&2, S.Frames()>}
  %Equal.sym(List<&2, S.Frames()>, S.Watched.entries(es, List.append(&2, S.Frames(), as, [Con{f, fs}])), List.append(&2, S.Frames(), S.Watched.entries(es, as), [Con{f, fs}]), entries.app(es, as, Con{f, fs})) : {S.Watched.own(own, False{}, _) == List.append(&2, S.Frames(), Watched(own, es, xs), [Con{f, fs}]) : List<&2, S.Frames()>}
  own.app(own, S.Watched.entries(es, as), Con{f, fs})

def noted.len(xs: List<&2, S.Noted>) -> {List.length(&2, S.Frames(), S.Watched.noted(xs)) == List.length(&2, S.Noted, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{S.Noted{_, _}, +rest}:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, S.Frames(), S.Watched.noted(rest)), List.length(&2, S.Noted, rest), noted.len(rest))

def entries.len(es: List<&2, S.Entry>, +as: List<&2, S.Frames()>) -> {List.length(&2, S.Frames(), S.Watched.entries(es, as)) == Nat.add(List.length(&2, S.Entry, es), List.length(&2, S.Frames(), as)) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, S.Frames(), S.Watched.entries(rest, as)), Nat.add(List.length(&2, S.Entry, rest), List.length(&2, S.Frames(), as)), entries.len(rest, as))

def own.len(o: Maybe<&2, S.Own>, +as: List<&2, S.Frames()>) -> {List.length(&2, S.Frames(), S.Watched.own(o, False{}, as)) == Nat.add(S.Own.count(o), List.length(&2, S.Frames(), as)) : Nat}:
  match o:
    case None{}:
      {==}
    case Some{S.Own{_, S.Offer{_, _}, _}}:
      {==}

def watched.len(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>) -> {List.length(&2, S.Frames(), Watched(own, es, xs)) == J.Count(own, es, xs) : Nat}:
  +as = S.Watched.noted(xs)
  +le = List.length(&2, S.Entry, es)
  +lx = List.length(&2, S.Noted, xs)
  Equal.trans(Nat, List.length(&2, S.Frames(), Watched(own, es, xs)), Nat.add(S.Own.count(own), List.length(&2, S.Frames(), S.Watched.entries(es, as))), J.Count(own, es, xs), own.len(own, S.Watched.entries(es, as)),
    (%Equal.sym(Nat, List.length(&2, S.Frames(), S.Watched.entries(es, as)), Nat.add(le, List.length(&2, S.Frames(), as)), entries.len(es, as)) : {Nat.add(S.Own.count(own), _) == J.Count(own, es, xs) : Nat};
      %Equal.sym(Nat, List.length(&2, S.Frames(), as), lx, noted.len(xs)) : {Nat.add(S.Own.count(own), Nat.add(le, _)) == J.Count(own, es, xs) : Nat};
      Equal.sym(Nat, Nat.add(Nat.add(S.Own.count(own), le), lx), Nat.add(S.Own.count(own), Nat.add(le, lx)), K.add.assoc(S.Own.count(own), le, lx))))

# The memory after it
# -------------------

def P(+q: Nat) -> Nat:
  Q.times2(13n, q)

def Puts(+b: Nat, +c: Nat, +w: Nt.Wd) -> List<&2, S.Put>:
  [S.Put{Spot(b, c), w}, S.Put{b, Nt.Wd.raw{Nil{}}}]

# the buffer reaches the frames of all entries
def Long(+b: Nat, +q: Nat) -> Data:
  Gc.Le(2n+Nat.add(b, 958n), P(q))

def long.spot(+b: Nat, +c: Nat, +q: Nat, hc: Gc.Le(1n+c, 24n), le: Long(b, q)) -> Gc.Le(1n+Spot(b, c), P(q)):
  K.le.trans(1n+Spot(b, c), 2n+Nat.add(b, 958n), P(q), Li.le([b, c], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{24n}}], Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.k{958n}}}, (hc, Unit{}), {==}), le)

def long.low(+b: Nat, +q: Nat, le: Long(b, q)) -> Gc.Le(1n+b, P(q)):
  K.le.trans(1n+b, 2n+Nat.add(b, 958n), P(q), Li.le([b], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.k{958n}}}, Unit{}, {==}), le)

def first(+l: U32, +h: U32, +p: U32, +v: Mm.Buffers, n2: {U32.is_eq(U32.add(p, 1), p) == False{} : Bool}) -> {St.Get(Nr.Cs2(l, h, p), v, 1, p) == Some{l} : Maybe<&2, U32>}:
  %Equal.sym(Bool, U32.is_eq(U32.add(p, 1), p), False{}, n2) : {Bool.pick(Maybe<&2, U32>, _, Some{h}, St.Get([St.Store{1, p, l}], v, 1, p)) == Some{l} : Maybe<&2, U32>}
  %Equal.sym(Bool, U32.is_eq(p, p), True{}, Q.eq.same(p)) : {Bool.pick(Maybe<&2, U32>, _, Some{l}, Me.Read(v, 1, p)) == Some{l} : Maybe<&2, U32>}
  {==}

def second(+l: U32, +h: U32, +p: U32, +v: Mm.Buffers) -> {St.Get(Nr.Cs2(l, h, p), v, 1, U32.add(p, 1)) == Some{h} : Maybe<&2, U32>}:
  +i = U32.add(p, 1)
  %Equal.sym(Bool, U32.is_eq(i, i), True{}, Q.eq.same(i)) : {Bool.pick(Maybe<&2, U32>, _, Some{h}, St.Get([St.Store{1, p, l}], v, 1, i)) == Some{h} : Maybe<&2, U32>}
  {==}

def sub.none(a: Nat) -> {Nat.sub(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

# the writes are where the lane has its watched frames
def in.area(+start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +c: Nat, +w: Nt.Wd, +hc: Gc.Le(1n+c, 24n)) -> S.Puts.in(Puts(b, c, w), Wa.Area(S.Space{start, lim, Nat.add(960n, b), old, r, y})):
  %Equal.sym(Nat, Nat.sub(b, 0n), b, sub.none(b)) : S.Puts.in(Puts(b, c, w), [Gc.Spot{_, S.Watch.words()}])
  (Inl{(Li.le([b, c], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==}),
      Li.le([b, c], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{24n}}], Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{960n}, Li.E.v{0n}}, (hc, Unit{}), {==}))},
    (Inl{(K.le.refl(b), Li.le([b], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{960n}, Li.E.v{0n}}, Unit{}, {==}))}, Unit{}))

# The registers
# -------------

# where the memory of the lane starts, as the machine reads it
def base.of(+n: Lr.Nums, +v: Mm.Buffers, +a: Nat, h: Ls.Has(n, Nt.Wd.adr{a}, v, 0, 27n)) -> {Me.Read(v, 0, G.Reg.base()) == Some{Cd.Low8(a)} : Maybe<&2, U32>}:
  (+lo, (_, ((_, (e, _)), (x, _)))) = h
  %Equal.trans(U32, lo, Lr.Number(n, Cd.Word32.k{Cd.Low8(a)}), Cd.Low8(a), e, Ex.number.k(n, Cd.Low8(a))) : {Me.Read(v, 0, G.Reg.base()) == Some{_} : Maybe<&2, U32>}
  x

def base(+n: Lr.Nums, +v: Mm.Buffers, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, h: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y})) -> {Me.Read(v, 0, G.Reg.base()) == Some{Cd.Low8(Nat.add(960n, b))} : Maybe<&2, U32>}:
  (_, (_, (_, (_, (_, x))))) = h
  base.of(n, v, Nat.add(960n, b), x)

def base.shr(+b: Nat, +q: Nat, +fq: Wa.Fits16(q), +le: Long(b, q)) -> Nr.Reg.shr(Cd.Low8(Nat.add(960n, b)), Ls.At(Nat.add(960n, b))):
  +a = Nat.add(960n, b)
  +la = {Li.le([b, P(q)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.k{958n}}}, Li.E.v{1n}}], Li.E.a{Li.E.k{960n}, Li.E.v{0n}}, Li.E.v{1n}, (le, Unit{}), {==}) : Gc.Le(a, P(q))}
  +f = {D0.fits.times2(3n, Nu.n29(), a, N.fits.le(Nu.n29(), a, P(q), la, D0.fits.times2(13n, Nu.n16(), q, fq))) : {N.fits(Nu.n32(), Q.times2(3n, a)) == True{} : Bool}}
  %Rf.low8.right2(a, f) : {Me.Bin.eval(Sh.Bin.shr{}, Cd.Low8(a), 2) == Some{_} : Maybe<&2, U32>}
  Wo.shr(Cd.Low8(a), 2)

# LEMMA: the memory of a lane starts behind the first 1024 words
def low(+s: S.Space, +ss: List<&2, S.Lane>, +lane: Nat, of: A.Of(ss, lane, s), fit: S.Spaces.fit(ss, Tune.layout())) -> S.Space.fit(Tune.layout(), s):
  Wa.fits(ss, Tune.layout(), lane, s, of, fit)

def low.base(+start: Nat, +lim: Nat, +base: Nat, +old: Nat, r: Gc.Regs, y: S.Lay, h: S.Space.fit(Tune.layout(), S.Space{start, lim, base, old, r, y})) -> Gc.Le(U32.to_nat(1024), base):
  match r y h:
    case Gc.Regs{_, _, _, _, _, _, _, _} S.Lay{_, _} Tuple{a, _}:
      a

def start.of(+lane: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +v: Mm.Buffers, st: J.Stands(lane, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}, v)) -> Gc.Le(U32.to_nat(1024), base):
  ((fit, _), (of, _)) = st
  low.base(start, lim, base, old, r, y, low(S.Space{start, lim, base, old, r, y}, ss, lane, of, fit))
