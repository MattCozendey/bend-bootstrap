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
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/refs.bend as Rf
import ../../tuning.bend as Tune
import ./lanes_state.bend as S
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

def D(+vs: List<&2, U32>, +i: U32) -> U32:
  Maybe.default(&2, U32, Me.At(U32, vs, i, 0), 0)

def held.of(a: Maybe<&2, U32>, h: Le.Yes(Maybe.is_some(&2, U32, a))) -> {a == Some{Maybe.default(&2, U32, a, 0)} : Maybe<&2, U32>}:
  match a:
    case Some{_}:
      {==}
    case None{}:
      K.ff({None{} == Some{0} : Maybe<&2, U32>}, h)

def held(+vs: List<&2, U32>, +i: U32, r: Le.Room(vs), ok: Le.Yes(Le.Ok(i))) -> S.Vars.has(vs, i, D(vs, i)):
  held.of(Me.At(U32, vs, i, 0), Le.there(vs, i, r, ok))

def Kn(+vs: List<&2, U32>, +e: U32, +k: U32, +l: U32, +h: U32) -> Le.Sets():
  Nr.Vals(e, k, l, h, D(vs, G.Watch()), D(vs, G.Mode()), D(vs, G.Aged()), D(vs, G.Ripe()), D(vs, G.Spec()), D(vs, G.Ready()))

def known(+vs: List<&2, U32>, +e: U32, +k: U32, +l: U32, +h: U32, +r: Le.Room(vs), he: S.Vars.has(vs, G.Ent(), e), hk: S.Vars.has(vs, G.Fc(), k), hl: S.Vars.has(vs, G.KL(), l), hh: S.Vars.has(vs, G.KH(), h), ho: S.Vars.has(vs, G.On(), 1)) -> {Le.Puts(Kn(vs, e, k, l, h), vs) == vs : List<&2, U32>}:
  Le.selfs(Kn(vs, e, k, l, h), vs, (he, (hk, (hl, (hh, (held(vs, G.Watch(), r, {==}), (ho, (held(vs, G.Mode(), r, {==}), (held(vs, G.Aged(), r, {==}), (held(vs, G.Ripe(), r, {==}), (held(vs, G.Spec(), r, {==}), (held(vs, G.Ready(), r, {==}), Unit{}))))))))))))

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

def words(+m: H.Mem(), +n: Lr.Nums, +v: Mm.Buffers, +b: Nat, +c: Nat, +q: Nat, +l: U32, +h: U32, +w: Nt.Wd, +hc: Gc.Le(1n+c, 24n), +le: Long(b, q), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +hw: Lr.Is(n, w, l, h), +x: Ls.Words(m, n, v, 1, 0n), t: St.There(Cs(c, b, l, h), v)) ->
  Ls.Words(Mem(m, b, c, w), n, St.After(Cs(c, b, l, h), v), 1, 0n):
  (+i3, (+i2, (+i1, _))) = t
  +p = Ls.At(Spot(b, c))
  +c1 = {[St.Store{1, p, l}] : St.Stores()}
  +c2 = {Nr.Cs2(l, h, p) : St.Stores()}
  +u = St.After(c2, v)
  +w1 = {St.write(Nil{}, v, 1, p, l, Unit{}, i1) : {Me.Write(v, 1, p, l) == Some{St.After(c1, v)} : Maybe<&2, Mm.Buffers>}}
  +w2 = {St.write(c1, v, 1, U32.add(p, 1), h, (i1, Unit{}), i2) : {Me.Write(St.After(c1, v), 1, U32.add(p, 1), h) == Some{u} : Maybe<&2, Mm.Buffers>}}
  +put = {(%Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(v, 1, p, l), Some{St.After(c1, v)}, w1) : {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, _, +d => Me.Write(d, 1, U32.add(p, 1), h)) == Some{u} : Maybe<&2, Mm.Buffers>}; w2) : W.Put(v, 1, p, l, h, u)}
  Wa.low(Nt.Wds.set(m, Spot(b, c), w), b, n, u, St.After(Cs(c, b, l, h), v), q, U32.add(Gr.U(c), 1), fq,
    Equal.trans(Maybe<&2, U32>, W.Size(u, 1), W.Size(v, 1), Some{U32.mul(U32.from_nat(q), 16384)}, St.after.size(c2, v, 1, (i2, (i1, Unit{}))), pg), long.low(b, q, le), St.write(c2, v, 1, Ls.At(b), U32.add(Gr.U(c), 1), (i2, (i1, Unit{})), i3),
    Wa.both(m, Spot(b, c), n, v, u, q, w, l, h, fq, pg, long.spot(b, c, q, hc, le), put, hw, x))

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
