# A fork is noted
# ===============
#
# The proof of Note of ./lanes_jumps.bend, from the run of lanes_note_run.bend and the memory of lanes_watch.bend. The base of the lane is the word 960 + b: the frames are from the word 1 + b on.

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

def not.less(+c: Nat, +k: Nat, +hc: Gc.Le(1n+c, 24n), +hk: Gc.Le(k, c)) -> {U32.is_lt(U32.add(Gr.U(c), 1), Gr.U(k)) == False{} : Bool}:
  %Equal.sym(U32, U32.add(Gr.U(c), 1), Gr.U(1n+c), next(c)) : {U32.is_lt(_, Gr.U(k)) == False{} : Bool}
  Fn.lt.no(1n+c, k, few(1n+c, K.le.trans(1n+c, 24n, 25n, hc, {==})), few(k, Li.le([c, k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{24n}}, Li.Two{Li.E.v{1n}, Li.E.v{0n}}], Li.E.v{1n}, Li.E.k{25n}, (hc, (hk, Unit{})), {==})), K.le.trans(k, c, 1n+c, hk, K.le.succ(c, c, K.le.refl(c))))

def not.same(+c: Nat, +k: Nat, +hc: Gc.Le(1n+c, 24n), +hk: Gc.Le(k, c)) -> {U32.is_eq(U32.add(Gr.U(c), 1), Gr.U(k)) == False{} : Bool}:
  %Equal.sym(U32, U32.add(Gr.U(c), 1), Gr.U(1n+c), next(c)) : {U32.is_eq(_, Gr.U(k)) == False{} : Bool}
  Equal.trans(Bool, U32.is_eq(Gr.U(1n+c), Gr.U(k)), Nat.is_eq(1n+c, k), False{}, Fn.eq(1n+c, k, few(1n+c, K.le.trans(1n+c, 24n, 25n, hc, {==})), few(k, Li.le([c, k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{24n}}, Li.Two{Li.E.v{1n}, Li.E.v{0n}}], Li.E.v{1n}, Li.E.k{25n}, (hc, (hk, Unit{})), {==}))), Wa.ne.above(k, 1n+c, hk))

def not.zero(+c: Nat, +hc: Gc.Le(1n+c, 24n)) -> {U32.is_ne(U32.add(Gr.U(c), 1), 0) == True{} : Bool}:
  %Equal.sym(U32, U32.add(Gr.U(c), 1), Gr.U(1n+c), next(c)) : {U32.is_ne(_, 0) == True{} : Bool}
  Equal.cong(Bool, Bool, x => Bool.not(x), U32.is_eq(Gr.U(1n+c), Gr.U(0n)), False{}, Fn.eq(1n+c, 0n, few(1n+c, K.le.trans(1n+c, 24n, 25n, hc, {==})), {==}))

def below(+c: Nat, +hc: Gc.Le(c, 24n), h: {U32.is_lt(Gr.U(c), G.Entries.most()) == True{} : Bool}) -> Gc.Le(1n+c, 24n):
  K.lt.le(c, 24n, Equal.trans(Bool, Nat.is_lt(c, 24n), U32.is_lt(Gr.U(c), Gr.U(24n)), True{}, Equal.sym(Bool, U32.is_lt(Gr.U(c), Gr.U(24n)), Nat.is_lt(c, 24n), Fn.lt(c, 24n, few(c, K.le.trans(c, 24n, 25n, hc, {==})), {==})), h))

# only a lane with fewer entries than all notes one
def free(+g: U32, +e: U32, +l: U32, +w: U32, +md: U32, q: {Nr.Notes(g, e, l, w, md) == True{} : Bool}) -> {U32.is_lt(e, G.Entries.most()) == True{} : Bool}:
  +n1 = U32.is_ne(l, w)
  +n2 = Bool.and(True{}, U32.is_ne(md, G.Mode.off()))
  +n3 = Bool.and(U32.is_lt(e, G.Entries.most()), True{})
  K.and.l(U32.is_lt(e, G.Entries.most()), True{}, K.and.r(n2, n3, K.and.r(n1, Bool.and(n2, n3), K.and.r(Nr.Flag(g), Bool.and(n1, Bool.and(n2, n3)), q))))

# What the variables hold
# -----------------------

def Kn(+vs: List<&2, U32>, +e: U32, +k: U32, +l: U32, +h: U32) -> Le.Sets():
  Nr.Vals(e, k, l, h, T.D(vs, G.Watch()), T.D(vs, G.Mode()), T.D(vs, G.Aged()), T.D(vs, G.Ripe()), T.D(vs, G.Spec()), T.D(vs, G.Ready()))

def known(+vs: List<&2, U32>, +e: U32, +k: U32, +l: U32, +h: U32, +r: Le.Room(vs), he: S.Vars.has(vs, G.Ent(), e), hk: S.Vars.has(vs, G.Fc(), k), hl: S.Vars.has(vs, G.KL(), l), hh: S.Vars.has(vs, G.KH(), h), ho: S.Vars.has(vs, G.On(), 1)) -> {Le.Puts(Kn(vs, e, k, l, h), vs) == vs : List<&2, U32>}:
  Le.selfs(Kn(vs, e, k, l, h), vs, (he, (hk, (hl, (hh, (T.held(vs, G.Watch(), r, {==}), (ho, (T.held(vs, G.Mode(), r, {==}), (T.held(vs, G.Aged(), r, {==}), (T.held(vs, G.Ripe(), r, {==}), (T.held(vs, G.Spec(), r, {==}), (T.held(vs, G.Ready(), r, {==}), Unit{}))))))))))))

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

def Mem(+m: H.Mem(), +b: Nat, +c: Nat, +w: Nt.Wd) -> H.Mem():
  S.Puts.on(Puts(b, c, w), m)

def Cs(+c: Nat, +b: Nat, +l: U32, +h: U32) -> St.Stores():
  Nr.Cs3(Gr.U(c), l, h, Ls.At(Spot(b, c)), Ls.At(b))

# the buffer reaches the frames of all entries
def Long(+b: Nat, +q: Nat) -> Data:
  Gc.Le(2n+Nat.add(b, 958n), P(q))

def long.spot(+b: Nat, +c: Nat, +q: Nat, hc: Gc.Le(1n+c, 24n), le: Long(b, q)) -> Gc.Le(1n+Spot(b, c), P(q)):
  K.le.trans(1n+Spot(b, c), 2n+Nat.add(b, 958n), P(q), Li.le([b, c], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{24n}}], Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.k{958n}}}, (hc, Unit{}), {==}), le)

def long.low(+b: Nat, +q: Nat, le: Long(b, q)) -> Gc.Le(1n+b, P(q)):
  K.le.trans(1n+b, 2n+Nat.add(b, 958n), P(q), Li.le([b], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.k{958n}}}, Unit{}, {==}), le)

def slots(+v: Mm.Buffers, +b: Nat, +c: Nat, +q: Nat, +hc: Gc.Le(1n+c, 24n), +le: Long(b, q), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +l: U32, +h: U32) -> St.There(Cs(c, b, l, h), v):
  +one = Rf.buf.in.slot(v, 1, q, Spot(b, c), pg, fq, long.spot(b, c, q, hc, le))
  +low = Rf.buf.in.slot(v, 1, q, b, pg, fq, long.low(b, q, le))
  +I1 = {Ls.At(Spot(b, c)) : U32}
  (K.p2.fst(W.In(v, 1, Ls.At(b)), W.In(v, 1, U32.add(Ls.At(b), 1)), low), (K.p2.snd(W.In(v, 1, I1), W.In(v, 1, U32.add(I1, 1)), one), (K.p2.fst(W.In(v, 1, I1), W.In(v, 1, U32.add(I1, 1)), one), Unit{})))

def first(+l: U32, +h: U32, +p: U32, +v: Mm.Buffers, n2: {U32.is_eq(U32.add(p, 1), p) == False{} : Bool}) -> {St.Get(Nr.Cs2(l, h, p), v, 1, p) == Some{l} : Maybe<&2, U32>}:
  %Equal.sym(Bool, U32.is_eq(U32.add(p, 1), p), False{}, n2) : {Bool.pick(Maybe<&2, U32>, _, Some{h}, St.Get([St.Store{1, p, l}], v, 1, p)) == Some{l} : Maybe<&2, U32>}
  %Equal.sym(Bool, U32.is_eq(p, p), True{}, Q.eq.same(p)) : {Bool.pick(Maybe<&2, U32>, _, Some{l}, Me.Read(v, 1, p)) == Some{l} : Maybe<&2, U32>}
  {==}

def second(+l: U32, +h: U32, +p: U32, +v: Mm.Buffers) -> {St.Get(Nr.Cs2(l, h, p), v, 1, U32.add(p, 1)) == Some{h} : Maybe<&2, U32>}:
  +i = U32.add(p, 1)
  %Equal.sym(Bool, U32.is_eq(i, i), True{}, Q.eq.same(i)) : {Bool.pick(Maybe<&2, U32>, _, Some{h}, St.Get([St.Store{1, p, l}], v, 1, i)) == Some{h} : Maybe<&2, U32>}
  {==}

def words(+m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +b: Nat, +c: Nat, +q: Nat, +l: U32, +h: U32, +w: Nt.Wd, +hc: Gc.Le(1n+c, 24n), +le: Long(b, q), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +hw: Lw.Is(n, ms, w, l, h), +x: Lw.Words(m, n, ms, v, 1, 0n), t: St.There(Cs(c, b, l, h), v)) ->
  Lw.Words(Mem(m, b, c, w), n, ms, St.After(Cs(c, b, l, h), v), 1, 0n):
  (+i3, (+i2, (+i1, _))) = t
  +p = Ls.At(Spot(b, c))
  +c2 = {Nr.Cs2(l, h, p) : St.Stores()}
  +u = St.After(c2, v)
  +t2 = {(i2, (i1, Unit{})) : St.There(c2, v)}
  +f1 = Wa.fits31(Spot(b, c), q, fq, Wa.before(Spot(b, c), P(q), long.spot(b, c, q, hc, le)))
  +n2 = Q.eq.sym(p, U32.add(p, 1), False{}, Ls.at.ne.next(Spot(b, c), f1))
  +e = U32.add(Gr.U(c), 1)
  +z = Ls.At(b)
  +c1 = {[St.Store{1, z, e}] : St.Stores()}
  +pu = {Equal.trans(Maybe<&2, U32>, W.Size(u, 1), W.Size(v, 1), Some{U32.mul(U32.from_nat(q), 16384)}, St.after.size(c2, v, 1, t2), pg) : Wa.Pages(u, q)}
  +i4 = W.in.move(v, u, 1, z, St.after.size(c2, v, 1, t2), i3)
  +low = Wa.blank(n, ms, St.After(c1, u), q, b, fq, Equal.trans(Maybe<&2, U32>, W.Size(St.After(c1, u), 1), W.Size(u, 1), Some{U32.mul(U32.from_nat(q), 16384)}, St.after.size(c1, u, 1, (i4, Unit{})), pu), long.low(b, q, le))
  Wa.put(Nt.Wds.set(m, Spot(b, c), w), b, n, ms, c1, u, q, Nt.Wd.raw{Nil{}}, (i4, Unit{}), fq, pu, (({==}, Inl{{==}}), Unit{}), long.low(b, q, le), low,
    Wa.put(m, Spot(b, c), n, ms, c2, v, q, w, t2, fq, pg, (({==}, Inr{{==}}), (({==}, Inl{{==}}), Unit{})), long.spot(b, c, q, hc, le),
      (l, (h, (hw, (Equal.trans(Maybe<&2, U32>, Me.Read(u, 1, p), St.Get(c2, v, 1, p), Some{l}, St.get(c2, v, 1, p, t2), first(l, h, p, v, n2)), Equal.trans(Maybe<&2, U32>, Me.Read(u, 1, U32.add(p, 1)), St.Get(c2, v, 1, U32.add(p, 1)), Some{h}, St.get(c2, v, 1, U32.add(p, 1), t2), second(l, h, p, v)))))), x))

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

def wrote(+m: H.Mem(), +b: Nat, +c: Nat, +w: Nt.Wd, +hc: Gc.Le(1n+c, 24n)) -> S.Wrote(m, Mem(m, b, c, w), [Gc.Spot{Nat.sub(Spot(b, 0n), 1n), 25n}]):
  %Equal.sym(Nat, Nat.sub(Nat.add(b, 0n), 0n), Nat.add(b, 0n), sub.none(Nat.add(b, 0n))) : S.Wrote(m, Mem(m, b, c, w), [Gc.Spot{_, 25n}])
  %Equal.sym(Nat, Nat.add(b, 0n), b, K.add.zero(b)) : S.Wrote(m, Mem(m, b, c, w), [Gc.Spot{_, 25n}])
  (Puts(b, c, w), ({==}, (Inl{(Li.le([b, c], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==}),
      Li.le([b, c], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{24n}}], Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{25n}, Li.E.v{0n}}, (hc, Unit{}), {==}))},
    (Inl{(K.le.refl(b), Li.le([b], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{25n}, Li.E.v{0n}}, Unit{}, {==}))}, Unit{}))))

# the arrays are where they were
def grows(+m: H.Mem(), +b: Nat, +c: Nat, +w: Nt.Wd, +hb: Gc.Le(64n, b)) -> Ah.Grows(m, Mem(m, b, c, w)):
  +two = {K.le.trans(2n, 64n, b, {==}, hb) : Gc.Le(2n, b)}
  Inl{Wa.get.other(Puts(b, c, w), m, Nt.Flat.at(), (Wa.ne.above(Nt.Flat.at(), Spot(b, c), Li.le([b, c], [Li.Two{Li.E.k{2n}, Li.E.v{0n}}], Li.E.k{2n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, (two, Unit{}), {==})), (Wa.ne.above(Nt.Flat.at(), b, two), Unit{})))}

# the frame is found where it was written
def found(+m: H.Mem(), +b: Nat, +c: Nat, +w: Nt.Wd) -> {Nt.Mem.get(Mem(m, b, c, w), Spot(b, c)) == w : Nt.Wd}:
  +m1 = {Nt.Wds.set(m, Spot(b, c), w) : H.Mem()}
  Equal.trans(Nt.Wd, Nt.Mem.get(Mem(m, b, c, w), Spot(b, c)), Nt.Mem.get(m1, Spot(b, c)), w,
    M.get.other(m1, b, Spot(b, c), Nt.Wd.raw{Nil{}}, K.lt.ne(b, Spot(b, c), K.le.lt(b, Spot(b, c), Li.le([b, c], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==})))), M.get.same(m, Spot(b, c), w))

def watched(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +m: H.Mem(), +shown: H.Spots(), +b: Nat, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +w: Nt.Wd, +k: H.Keeps(m, y, shown, Mem(m, b, J.Count(own, es, xs), w), y, shown), +g: Ah.Grows(m, Mem(m, b, J.Count(own, es, xs), w)),
  hh: S.Holds(m, y, shown, Re.Frames.tree(Con{f, fs}), w), hwa: S.Watched.at(Watched(own, es, xs), m, y, shown, Spot(b, 0n))) -> S.Watched.at(Watched(own, es, List.append(&2, S.Noted, xs, [S.Noted{f, fs}])), Mem(m, b, J.Count(own, es, xs), w), y, shown, Spot(b, 0n)):
  +c = J.Count(own, es, xs)
  +L = {Watched(own, es, xs) : List<&2, S.Frames()>}
  +el = watched.len(own, es, xs)
  +m2 = {Mem(m, b, c, w) : H.Mem()}
  +len = List.length(&2, S.Frames(), L)
  %Equal.sym(List<&2, S.Frames()>, Watched(own, es, List.append(&2, S.Noted, xs, [S.Noted{f, fs}])), List.append(&2, S.Frames(), L, [Con{f, fs}]), watched.app(own, es, xs, f, fs)) : S.Watched.at(_, m2, y, shown, Spot(b, 0n))
  Wa.more(L, Con{f, fs}, m2, y, shown, Spot(b, 0n),
    Wa.stay(L, m, y, shown, Puts(b, c, w), Spot(b, 0n), k, g,
      (%Equal.sym(Nat, len, c, el) : Wa.Misses(_, Puts(b, c, w), Spot(b, 0n));
        Wa.far.puts(c, Spot(b, 0n), Spot(b, c), b, w, Nt.Wd.raw{Nil{}}, Li.le([b, c], [], Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==}), Li.le([b], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}, Unit{}, {==}))), hwa),
    (%Equal.sym(Nat, len, c, el) : S.Holds(m2, y, shown, Re.Frames.tree(Con{f, fs}), Nt.Mem.get(m2, Nat.add(_, Spot(b, 0n))));
      %Equal.sym(Nat, Nat.add(c, Spot(b, 0n)), Spot(b, c), Li.eq([b, c], Nil{}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==}, {==})) : S.Holds(m2, y, shown, Re.Frames.tree(Con{f, fs}), Nt.Mem.get(m2, _));
      %Equal.sym(Nt.Wd, Nt.Mem.get(m2, Spot(b, c)), w, found(m, b, c, w)) : S.Holds(m2, y, shown, Re.Frames.tree(Con{f, fs}), _);
      H.keep(m, y, shown, m2, y, shown, Re.Frames.tree(Con{f, fs}), w, k, g, hh)))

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

# Noted
# -----

# the variables that changed
def Xs(+c: Nat, +k: U32, +l: U32, +p: U32, +sv: U32, +rv: U32, +a1: U32, +r1: U32) -> Le.Sets():
  Nr.Last(l, sv, rv, [Le.Known{G.Ripe(), r1}, Le.Known{G.Fc(), k}, Le.Known{G.Aged(), a1}, Le.Known{G.Ent(), U32.add(Gr.U(c), 1)}, Le.Known{G.U0(), p}])

def only1(+v: Mm.Buffers, +b: Nat, +c: Nat, +l: U32, +h: U32, +t: St.There(Cs(c, b, l, h), v)) -> J.Only(v, St.After(Cs(c, b, l, h), v), 1, [Ls.At(Spot(b, c)), U32.inc(Ls.At(Spot(b, c))), U32.sub(Ls.At(Spot(b, 0n)), 2)]):
  +p = Ls.At(Spot(b, c))
  +u = St.After(Cs(c, b, l, h), v)
  %count.root(b) : J.Only(v, u, 1, [p, U32.inc(p), _])
  %Oi.u32.inc_eq(p) : J.Only(v, u, 1, [p, _, Ls.At(b)])
  +i => +g => T.only(Cs(c, b, l, h), v, 1, t)(i)(T.turn(U32.is_eq(p, i), U32.is_eq(U32.add(p, 1), i), U32.is_eq(Ls.At(b), i), g))

def yes(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +lane: Nat, +q: Nat, +g: U32, +w: Nt.Wd, +room: Le.Room(vs), +rm: J.Room(own, es, xs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Long(b, q), +hb: Gc.Le(64n, b),
  +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +he: S.Vars.has(vs, G.Ent(), Gr.U(J.Count(own, es, xs))), +hf: S.Vars.has(vs, G.Fc(), Gr.U(J.Offered(own, es))), +hj: S.Vars.has(vs, G.Join(), 0),
  +hown: S.Own.at(own, v, two), +hoff: S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))), +hwa: S.Watched.at(Watched(own, es, xs), m, y, shown, Spot(b, 0n)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n),
  +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +h84: S.Vars.has(vs, G.Again(), 0), +hw: Lr.Is(n, w, l, h), +hho: S.Holds(m, y, shown, Re.Frames.tree(Con{f, fs}), w), +fg: {Me.Read(v, 1, U32.add(U32.shrn(l, 2n), 1)) == Some{g} : Maybe<&2, U32>},
  +qq: {Nr.Notes(g, Gr.U(J.Count(own, es, xs)), l, T.D(vs, G.Watch()), T.D(vs, G.Mode())) == True{} : Bool}) ->
  J.Notes(G.Seq(G.Note(), G.Top.late()), own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, f, fs, J.Note.vars()):
  +c = J.Count(own, es, xs)
  +ko = J.Offered(own, es)
  +e = Gr.U(c)
  +k = Gr.U(ko)
  +p = Ls.At(Spot(b, c))
  +z = Ls.At(b)
  +hc = below(c, K.p2.fst(Gc.Le(c, 24n), Gc.Le(ko, 8n), rm), free(g, e, l, T.D(vs, G.Watch()), T.D(vs, G.Mode()), qq))
  +hk = {K.le.add(ko, List.length(&2, S.Noted, xs)) : Gc.Le(ko, c)}
  +t = slots(v, b, c, q, hc, le, fq, pg, l, h)
  +cs = {Cs(c, b, l, h) : St.Stores()}
  +u = St.After(cs, v)
  +fp = Wa.fits31(Spot(b, c), q, fq, Wa.before(Spot(b, c), P(q), long.spot(b, c, q, hc, le)))
  +fz = Wa.fits31(b, q, fq, Wa.before(b, P(q), long.low(b, q, le)))
  +e1 = U32.add(e, 1)
  +a1 = Me.Pick(Me.Bit(U32.is_lt(e1, T.D(vs, G.Aged()))), e1, T.D(vs, G.Aged()))
  +r1 = Me.Pick(Me.Bit(U32.is_lt(e1, T.D(vs, G.Ripe()))), e1, T.D(vs, G.Ripe()))
  +sv = Nr.Spec.v(e, k, l, h, T.D(vs, G.Watch()), T.D(vs, G.Mode()), T.D(vs, G.Aged()), T.D(vs, G.Ripe()), T.D(vs, G.Spec()), T.D(vs, G.Ready()), p, vs, v, z)
  +rv = U32.and(T.D(vs, G.Ready()), Nr.Mask(e1))
  +X = {Xs(c, k, l, p, sv, rv, a1, r1) : Le.Sets()}
  +ws = {Le.Puts(X, vs) : List<&2, U32>}
  +m2 = {Mem(m, b, c, w) : H.Mem()}
  +ys = {List.append(&2, S.Noted, xs, [S.Noted{f, fs}]) : List<&2, S.Noted>}
  +ec = more(own, es, xs, S.Noted{f, fs})
  +e0 = Wa.same0(cs, v, t, {==})
  +g2 = grows(m, b, c, w, hb)
  +kp = Wa.keeps(Tune.layout(), m, shown, notes, ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}, of, fine, Puts(b, c, w), in.area(start, lim, b, old, r, y, c, w, hc))
  +i3 = K.p2.fst(W.In(v, 1, z), St.There(Nr.Cs2(l, h, p), v), t)
  +t2 = K.p2.snd(W.In(v, 1, z), St.There(Nr.Cs2(l, h, p), v), t)
  +i2 = K.p2.fst(W.In(v, 1, U32.add(p, 1)), St.There([St.Store{1, p, l}], v), t2)
  +i1 = K.p2.fst(W.In(v, 1, p), Unit, K.p2.snd(W.In(v, 1, U32.add(p, 1)), St.There([St.Store{1, p, l}], v), t2))
  +n1 = places(b, Spot(b, c), fz, fp, Li.le([b, c], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==}))
  +n2 = Q.eq.sym(p, U32.add(p, 1), False{}, Ls.at.ne.next(Spot(b, c), fp))
  (ws, (u, (ys, (m2,
    ((%known(vs, e, k, l, h, room, he, hf, hl, hh, ho) : {Me.Code.run(G.Seq(G.Note(), G.Top.late()), 0, 0, 0, _, v) == Some{Me.St{Le.Puts(X, _), u}} : R.End()};
      Nr.noted(e, k, l, h, T.D(vs, G.Watch()), T.D(vs, G.Mode()), T.D(vs, G.Aged()), T.D(vs, G.Ripe()), T.D(vs, G.Spec()), T.D(vs, G.Ready()), vs, v, g, Cd.Low8(Nat.add(960n, b)), Ls.At(Nat.add(960n, b)), p, z, room, h84, fg, qq,
        base(n, v, start, lim, b, old, r, y, hsp), base.shr(b, q, fq, le), root(b, c), count(b), i1, i2, i3, n1, n2, not.less(c, ko, hc, hk), not.same(c, ko, hc, hk), not.zero(c, hc), Gr.forth(e, 1))),
    (Inr{{==}},
    ((%Equal.sym(Nat, J.Count(own, es, ys), 1n+c, ec) : Gc.And(Gc.Le(_, 24n), Gc.Le(ko, 8n)); (hc, K.p2.snd(Gc.Le(c, 24n), Gc.Le(ko, 8n), rm))),
    (((Le.knows(X, vs, G.Rel(), Gr.U(Sl.Slice.links(two)), room, {==}, hr), (Le.knows(X, vs, G.On(), 1, room, {==}, ho),
        ((%Equal.sym(Nat, J.Count(own, es, ys), 1n+c, ec) : S.Vars.has(ws, G.Ent(), Gr.U(_)); %next(c) : S.Vars.has(ws, G.Ent(), _); Le.knows(X, vs, G.Ent(), e1, room, {==}, {==})),
        (Le.knows(X, vs, G.Fc(), k, room, {==}, {==}), Le.knows(X, vs, G.Join(), 0, room, {==}, hj))))),
      ((%Equal.sym(Nat, J.Count(own, es, ys), 1n+c, ec) : J.Last(_, ko, ws, u, two, S.Space{start, lim, Nat.add(960n, b), old, r, y});
        (l, (Equal.trans(Maybe<&2, U32>, Me.Read(u, 1, p), St.Get(cs, v, 1, p), Some{l}, St.get(cs, v, 1, p, t), Nr.seen(e, l, h, p, z, v, n1, n2)),
          (Le.knows(X, vs, G.Watch(), l, room, {==}, {==}), Inr{(Wa.ne.above(ko, 1n+c, hk), Le.knows(X, vs, G.Phase(), 0, room, {==}, {==}))})))),
      (Wa.own0(own, v, u, e0, two, hown), (Wa.offers0(es, v, u, e0, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own)))), hoff),
      (watched(own, es, xs, m, shown, b, y, f, fs, l, h, w, kp, g2, hho, hwa),
      (Wa.space0(n, v, u, e0, S.Space{start, lim, Nat.add(960n, b), old, r, y}, hsp), words(m, n, ms, v, b, c, q, l, h, w, hc, le, fq, pg, Fr.held(S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, f, fs, n, ms, w, l, h, hw, hho), hwo, t))))))),
    (wrote(m, b, c, w, hc),
    (+i => +j => Le.but(X, J.Note.vars(), vs, room, {==}, {==})(i)(j),
    (only1(v, b, c, l, h, t), (T.only(cs, v, 0, t), (T.only(cs, v, 2, t), T.only(cs, v, 3, t))))))))))))))

# Left out
# --------

def no(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +rm: J.Room(own, es, xs), run: J.Runs(G.Seq(G.Note(), G.Top.late()), vs, v, vs, v), tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y})) -> J.Notes(G.Seq(G.Note(), G.Top.late()), own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, f, fs, J.Note.vars()):
  (vs, (v, (xs, (m, (run, (Inl{{==}}, (rm, (tr, (A.wrote.refl(m, [Gc.Spot{Nat.sub(S.Space.watch(S.Space{start, lim, Nat.add(960n, b), old, r, y}, 0n), 1n), 25n}]), (+i => _ => {==}, (+i => _ => {==}, (+i => _ => {==}, (+i => _ => {==}, +i => _ => {==})))))))))))))

# The law
# -------

def split(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +lane: Nat, +q: Nat, +g: U32, +w: Nt.Wd, +room: Le.Room(vs), +rm: J.Room(own, es, xs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Long(b, q), +hb: Gc.Le(64n, b), tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +h84: S.Vars.has(vs, G.Again(), 0), +hw: Lr.Is(n, w, l, h), +hho: S.Holds(m, y, shown, Re.Frames.tree(Con{f, fs}), w), +fg: {Me.Read(v, 1, U32.add(U32.shrn(l, 2n), 1)) == Some{g} : Maybe<&2, U32>}, +qq: {Nr.Notes(g, Gr.U(J.Count(own, es, xs)), l, T.D(vs, G.Watch()), T.D(vs, G.Mode())) == True{} : Bool}) -> J.Notes(G.Seq(G.Note(), G.Top.late()), own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, f, fs, J.Note.vars()):
  ((+hr, (+ho, (+he, (+hf, +hj)))), (_, (+hown, (+hoff, (+hwa, (+hsp, +hwo)))))) = tr
  yes(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, f, fs, l, h, lane, q, g, w, room, rm, fine, of, fq, pg, le, hb, hr, ho, he, hf, hj, hown, hoff, hwa, hsp, hwo, hl, hh, h84, hw, hho, fg, qq)

def left(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +g: U32, +room: Le.Room(vs), +rm: J.Room(own, es, xs), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +h84: S.Vars.has(vs, G.Again(), 0), +fg: {Me.Read(v, 1, U32.add(U32.shrn(l, 2n), 1)) == Some{g} : Maybe<&2, U32>}, +qq: {Nr.Notes(g, Gr.U(J.Count(own, es, xs)), l, T.D(vs, G.Watch()), T.D(vs, G.Mode())) == False{} : Bool}, tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}), tr2: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y})) -> J.Notes(G.Seq(G.Note(), G.Top.late()), own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, f, fs, J.Note.vars()):
  ((_, (+ho, (+he, (+hf, _)))), _) = tr
  no(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, f, fs, l, h, rm, (%known(vs, Gr.U(J.Count(own, es, xs)), Gr.U(J.Offered(own, es)), l, h, room, he, hf, hl, hh, ho) : J.Runs(G.Seq(G.Note(), G.Top.late()), _, v, _, v);
    Nr.left(Gr.U(J.Count(own, es, xs)), Gr.U(J.Offered(own, es)), l, h, T.D(vs, G.Watch()), T.D(vs, G.Mode()), T.D(vs, G.Aged()), T.D(vs, G.Ripe()), T.D(vs, G.Spec()), T.D(vs, G.Ready()), vs, v, g, room, h84, fg, qq)), tr2)

def either(a: Bool, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +lane: Nat, +room: Le.Room(vs), +rm: J.Room(own, es, xs), +q: Nat, +g: U32, +w: Nt.Wd, +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Long(b, q), +hb: Gc.Le(64n, b), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +h84: S.Vars.has(vs, G.Again(), 0), +tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hw: Lr.Is(n, w, l, h), +hho: S.Holds(m, y, shown, Re.Frames.tree(Con{f, fs}), w), +fg: {Me.Read(v, 1, U32.add(U32.shrn(l, 2n), 1)) == Some{g} : Maybe<&2, U32>},
  +qq: {Nr.Notes(g, Gr.U(J.Count(own, es, xs)), l, T.D(vs, G.Watch()), T.D(vs, G.Mode())) == a : Bool}) -> J.Notes(G.Seq(G.Note(), G.Top.late()), own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, f, fs, J.Note.vars()):
  match a:
    case True{}:
      split(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, f, fs, l, h, lane, q, g, w, room, rm, fine, of, fq, pg, le, hb, tr, hl, hh, h84, hw, hho, fg, qq)
    case False{}:
      left(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, f, fs, l, h, g, room, rm, hl, hh, h84, fg, qq, tr, tr)

def flag(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +lane: Nat, +room: Le.Room(vs), +rm: J.Room(own, es, xs), +q: Nat, +w: Nt.Wd, +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Long(b, q), +hb: Gc.Le(64n, b), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +h84: S.Vars.has(vs, G.Again(), 0), +tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hw: Lr.Is(n, w, l, h), +hho: S.Holds(m, y, shown, Re.Frames.tree(Con{f, fs}), w), fg: Fr.Flags.read(v, l)) -> J.Notes(G.Seq(G.Note(), G.Top.late()), own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, f, fs, J.Note.vars()):
  (+g, +e) = fg
  either(Nr.Notes(g, Gr.U(J.Count(own, es, xs)), l, T.D(vs, G.Watch()), T.D(vs, G.Mode())), own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, f, fs, l, h, lane, room, rm, q, g, w, fine, of, fq, pg, le, hb, hl, hh, h84, tr, hw, hho, e, {==})

def cells(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y})) -> Lw.Words(m, n, ms, v, 1, 0n):
  (_, (_, (_, (_, (_, (_, x)))))) = tr
  x

def pages(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +lane: Nat, +room: Le.Room(vs), +rm: J.Room(own, es, xs), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +h84: S.Vars.has(vs, G.Again(), 0), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hb: Gc.Le(64n, b), re: J.Reaches(v, S.Space.watch(S.Space{start, lim, Nat.add(960n, b), old, r, y}, 958n)), +tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}), fw: J.Frame.word(n, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, f, fs, l, h)) -> J.Notes(G.Seq(G.Note(), G.Top.late()), own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, f, fs, J.Note.vars()):
  (+q, (+fq, (+pg, +le))) = re
  (+w, (+hw, +hho)) = fw
  flag(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, f, fs, l, h, lane, room, rm, q, w, fine, of, fq, pg, le, hb, hl, hh, h84, tr, hw, hho, Fr.flags(n, ms, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, f, fs, l, h, v, q, fq, pg, (w, (hw, hho)), cells(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, tr)))

def Goal(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +lane: Nat, +base: Nat) -> Type:
  J.Stands(lane, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}, v) -> J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}) -> J.Frame.word(n, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}, f, fs, l, h) ->
    J.Notes(G.Seq(G.Note(), G.Top.late()), own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}, f, fs, J.Note.vars())

def low(+s: S.Space, +ss: List<&2, S.Lane>, +lane: Nat, of: A.Of(ss, lane, s), fit: S.Spaces.fit(ss, Tune.layout())) -> S.Space.fit(Tune.layout(), s):
  Wa.fits(ss, Tune.layout(), lane, s, of, fit)

def low.base(+start: Nat, +lim: Nat, +base: Nat, +old: Nat, r: Gc.Regs, y: S.Lay, h: S.Space.fit(Tune.layout(), S.Space{start, lim, base, old, r, y})) -> Gc.Le(U32.to_nat(1024), base):
  match r y h:
    case Gc.Regs{_, _, _, _, _, _, _, _} S.Lay{_, _} Tuple{a, _}:
      a

def start.of(+lane: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +v: Mm.Buffers, st: J.Stands(lane, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}, v)) -> Gc.Le(U32.to_nat(1024), base):
  ((fit, _), (of, _)) = st
  low.base(start, lim, base, old, r, y, low(S.Space{start, lim, base, old, r, y}, ss, lane, of, fit))

def opened(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +lane: Nat, +room: Le.Room(vs), +rm: J.Room(own, es, xs), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +h84: S.Vars.has(vs, G.Again(), 0), st: J.Stands(lane, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, v), +tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}), fw: J.Frame.word(n, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, f, fs, l, h)) -> J.Notes(G.Seq(G.Note(), G.Top.late()), own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, f, fs, J.Note.vars()):
  (+fine, (+of, +re)) = st
  pages(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, f, fs, l, h, lane, room, rm, hl, hh, h84, fine, of, start.of(lane, m, shown, notes, ss, start, lim, Nat.add(960n, b), old, r, y, v, (fine, (of, re))), re, tr, fw)

def from(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +lane: Nat, +room: Le.Room(vs), +rm: J.Room(own, es, xs), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +h84: S.Vars.has(vs, G.Again(), 0)) -> Goal(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, f, fs, l, h, lane, Nat.add(960n, b)):
  +st => +tr => fw => opened(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, f, fs, l, h, lane, room, rm, hl, hh, h84, st, tr, fw)

def moved(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +lane: Nat, +room: Le.Room(vs), +rm: J.Room(own, es, xs), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +h84: S.Vars.has(vs, G.Again(), 0), +base: Nat, le: Gc.Le(960n, base)) -> Goal(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, f, fs, l, h, lane, base):
  %K.le.sub(960n, base, le) : Goal(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, f, fs, l, h, lane, _)
  from(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, Nat.sub(base, 960n), old, r, y, f, fs, l, h, lane, room, rm, hl, hh, h84)

def all(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, cs: S.Cells, s: S.Space, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +lane: Nat, +room: Le.Room(vs), +rm: J.Room(own, es, xs), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +h84: S.Vars.has(vs, G.Again(), 0), +st: J.Stands(lane, cs, s, v), tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, cs, s), fw: J.Frame.word(n, cs, s, f, fs, l, h)) -> J.Notes(G.Seq(G.Note(), G.Top.late()), own, es, xs, vs, v, n, ms, two, cs, s, f, fs, J.Note.vars()):
  match cs s st tr fw:
    case S.Cells{+m, +shown, +notes, +ss} S.Space{+start, +lim, +base, +old, +r, +y} +st0 tr0 fw0:
      moved(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, f, fs, l, h, lane, room, rm, hl, hh, h84, base, K.le.trans(960n, U32.to_nat(1024), base, {==}, start.of(lane, m, shown, notes, ss, start, lim, base, old, r, y, v, st0)))(st0)(tr0)(fw0)

# LEMMA
def note.law() -> J.Note.law():
  +lane => +own => +es => +xs => +vs => +v => +n => +ms => +two => +cs => +s => +f => +fs => +l => +h => +long => +rm => +st => tr => +hl => +hh => +h84 => fw =>
    all(own, es, xs, vs, v, n, ms, two, cs, s, f, fs, l, h, lane, T.room(vs, long), rm, hl, hh, h84, st, tr, fw)
