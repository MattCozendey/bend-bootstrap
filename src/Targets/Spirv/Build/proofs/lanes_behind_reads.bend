# What a lane knows, in buffers that read the same
# ================================================
# The mark and Before of ../../Machine/group.bend write nothing in control; Before may note a frame in the cells. So behind the operation the buffers read the same but for the cells (Like with the zones Free). As LEMMAS vars and looks of
# ./lanes_puts_vars.bend, where the buffers are the same ones.
# vs, bs: before; ws, cs: behind. js: the variables that are set on the way.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/turn_touches.bend as Tt
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/zones.bend as Zo
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_jumps.bend as J
import ./lanes_known_on.bend as Ko
import ./lanes_knows_on.bend as Kn
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_puts_vars.bend as Pv
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Sp
import ./lanes_state.bend as S
import ./lanes_stays.bend as Ls
import ./lanes_steps.bend as T

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

# no word of control, and the cells
def Free() -> Zo.Zones():
  [Zo.Zone{True{}, 0, 0n, 0n}, Zo.Zone{True{}, 1, 0n, 1073741824n}]

def Like(+bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Sa.Like(Free(), bs, cs)

# A word
# ------

def never.of(+a: Bool, +n: Nat) -> {Bool.or(Bool.and(a, Nat.is_lt(n, 0n)), False{}) == False{} : Bool}:
  %Equal.sym(Bool, Nat.is_lt(n, 0n), False{}, K.lt.none(n)) : {Bool.or(Bool.and(a, _), False{}) == False{} : Bool}
  Equal.trans(Bool, Bool.or(Bool.and(a, False{}), False{}), Bool.and(a, False{}), False{}, K.or.f(Bool.and(a, False{})), K.and.f(a))

def never(+j: U32) -> {Tt.Writes(Free(), 0, j) == False{} : Bool}:
  never.of(Nat.is_le(0n, U32.to_nat(j)), U32.to_nat(j))

def zero(+bs: Mm.Buffers, +cs: Mm.Buffers, +j: U32, h: Like(bs, cs)) -> {Me.Read(cs, 0, j) == Me.Read(bs, 0, j) : Mu()}:
  (a, _) = h
  K.p2.fst({Me.Read(cs, 0, j) == Me.Read(bs, 0, j) : Mu()}, {W.Size(cs, 0) == W.Size(bs, 0) : Mu()}, Sp.like.at(Free(), bs, cs, 0, j, never(j), a))

def two(+bs: Mm.Buffers, +cs: Mm.Buffers, +j: U32, h: Like(bs, cs)) -> {Me.Read(cs, 2, j) == Me.Read(bs, 2, j) : Mu()}:
  (_, (_, (a, _))) = h
  K.p2.fst({Me.Read(cs, 2, j) == Me.Read(bs, 2, j) : Mu()}, {W.Size(cs, 2) == W.Size(bs, 2) : Mu()}, Sp.like.at(Free(), bs, cs, 2, j, {==}, a))

def three(+bs: Mm.Buffers, +cs: Mm.Buffers, +j: U32, h: Like(bs, cs)) -> {Me.Read(cs, 3, j) == Me.Read(bs, 3, j) : Mu()}:
  (_, (_, (_, a))) = h
  K.p2.fst({Me.Read(cs, 3, j) == Me.Read(bs, 3, j) : Mu()}, {W.Size(cs, 3) == W.Size(bs, 3) : Mu()}, Sp.like.at(Free(), bs, cs, 3, j, {==}, a))

# the buffers that are not the cells
def Seen(+b: U32) -> Bool:
  Bool.or(U32.is_eq(b, 0), Bool.or(U32.is_eq(b, 2), U32.is_eq(b, 3)))

def read.next(p: Bool, +b: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +j: U32, +l: Like(bs, cs), +e: {U32.is_eq(b, 2) == p : Bool}, ok: {Bool.or(p, U32.is_eq(b, 3)) == True{} : Bool}) -> {Me.Read(cs, b, j) == Me.Read(bs, b, j) : Mu()}:
  match p:
    case True{}:
      %Equal.sym(U32, b, 2, Q.eq.of(b, 2, e)) : {Me.Read(cs, _, j) == Me.Read(bs, _, j) : Mu()}
      two(bs, cs, j, l)
    case False{}:
      %Equal.sym(U32, b, 3, Q.eq.of(b, 3, ok)) : {Me.Read(cs, _, j) == Me.Read(bs, _, j) : Mu()}
      three(bs, cs, j, l)

def read(p: Bool, +b: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +j: U32, +l: Like(bs, cs), +e: {U32.is_eq(b, 0) == p : Bool}, ok: {Bool.or(p, Bool.or(U32.is_eq(b, 2), U32.is_eq(b, 3))) == True{} : Bool}) -> {Me.Read(cs, b, j) == Me.Read(bs, b, j) : Mu()}:
  match p:
    case True{}:
      %Equal.sym(U32, b, 0, Q.eq.of(b, 0, e)) : {Me.Read(cs, _, j) == Me.Read(bs, _, j) : Mu()}
      zero(bs, cs, j, l)
    case False{}:
      read.next(U32.is_eq(b, 2), b, bs, cs, j, l, {==}, ok)

def read.at(m: Mu(), +b: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Like(bs, cs), +ok: {Seen(b) == True{} : Bool}) -> {Maybe.bind(&2, U32, U32, m, j => Me.Read(cs, b, j)) == Maybe.bind(&2, U32, U32, m, j => Me.Read(bs, b, j)) : Mu()}:
  match m:
    case None{}:
      {==}
    case Some{+j}:
      read(U32.is_eq(b, 0), b, bs, cs, j, l, {==}, ok)

# An expression that reads no cell
# --------------------------------

def Dry(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.at{+b, x}:
      Bool.and(Seen(b), Dry(x))
    case Sh.Exp.op{_, x, y}:
      Bool.and(Dry(x), Dry(y))
    case Sh.Exp.ones{x}:
      Dry(x)
    case Sh.Exp.pick{t, x, y}:
      Bool.and(Dry(t), Bool.and(Dry(x), Dry(y)))
    case _:
      True{}

def reads(e: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Like(bs, cs), +ok: {Dry(e) == True{} : Bool}) -> Ls.Reads(e, n, vs, bs, cs):
  match e ok:
    case Sh.Exp.at{+b, +x} +ok:
      (reads(x, n, vs, bs, cs, l, K.and.r(Seen(b), Dry(x), ok)), read.at(Me.Exp.eval(x, n, vs, bs), b, bs, cs, l, K.and.l(Seen(b), Dry(x), ok)))
    case Sh.Exp.op{_, +x, +y} +ok:
      (reads(x, n, vs, bs, cs, l, K.and.l(Dry(x), Dry(y), ok)), reads(y, n, vs, bs, cs, l, K.and.r(Dry(x), Dry(y), ok)))
    case Sh.Exp.ones{+x} +ok:
      reads(x, n, vs, bs, cs, l, ok)
    case Sh.Exp.pick{+t, +x, +y} +ok:
      +r = {K.and.r(Dry(t), Bool.and(Dry(x), Dry(y)), ok) : {Bool.and(Dry(x), Dry(y)) == True{} : Bool}}
      (reads(t, n, vs, bs, cs, l, K.and.l(Dry(t), Bool.and(Dry(x), Dry(y)), ok)), (reads(x, n, vs, bs, cs, l, K.and.l(Dry(x), Dry(y), r)), reads(y, n, vs, bs, cs, l, K.and.r(Dry(x), Dry(y), r))))
    case Sh.Exp.k{_} _:
      Unit{}
    case Sh.Exp.var{_} _:
      Unit{}
    case Sh.Exp.lane{} _:
      Unit{}

def Dry.all(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.set{_, e, d}:
      Bool.and(Dry(e), Dry.all(d))
    case _:
      True{}

def all(c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Like(bs, cs), +ok: {Dry.all(c) == True{} : Bool}) -> Ls.Reads.all(c, n, vs, bs, cs):
  match c ok:
    case Sh.Code.set{_, +e, +d} +ok:
      (reads(e, n, vs, bs, cs, l, K.and.l(Dry(e), Dry.all(d), ok)), all(d, n, vs, bs, cs, l, K.and.r(Dry(e), Dry.all(d), ok)))
    case Sh.Code.end{} _:
      Unit{}
    case Sh.Code.put{_, _, _, _} _:
      Unit{}
    case Sh.Code.if{_, _, _, _} _:
      Unit{}
    case Sh.Code.switch{_, _, _} _:
      Unit{}
    case Sh.Code.case{_, _} _:
      Unit{}

def stays(+c: Sh.Code, +n: U32, +vs: Vs(), +ws: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), +l: Like(bs, cs), +dr: {Dry.all(c) == True{} : Bool}, +ok: Le.Yes(Ls.Once(c)), +f: Le.Yes(Ls.Clear(c, js)), h: {Ls.Run(c, n, vs, bs) == Some{Me.St{vs, bs}} : Ls.Ends()}) -> {Ls.Run(c, n, ws, cs) == Some{Me.St{ws, cs}} : Ls.Ends()}:
  Ls.stays(c, n, vs, bs, ws, cs, js, r, r2, j, ok, f, all(c, n, vs, bs, cs, l, dr), h)

# What the lane knows
# -------------------

def words(l: Nat, +n: U32, +vs: Vs(), +ws: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), +k: Like(bs, cs), +fr: Le.Yes(Ko.Free(Ko.Codes(), js)), h: L.Stays(L.Words.code(l), n, Me.St{vs, bs})) -> L.Stays(L.Words.code(l), n, Me.St{ws, cs}):
  match l h:
    case 0n h:
      stays(G.Group.slice(L.Words.code(0n)), n, vs, ws, bs, cs, js, r, r2, j, k, {==}, {==}, Pv.words0(js, fr), h)
    case 1n+_ h:
      stays(G.Group.slice(L.Words.code(1n)), n, vs, ws, bs, cs, js, r, r2, j, k, {==}, {==}, Pv.words1(js, fr), h)

def lo(l: Nat, +n: U32, +vs: Vs(), +ws: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), +k: Like(bs, cs), +fr: Le.Yes(Ko.Free(Ko.Codes(), js)), h: L.Stays(L.Lo.code(l), n, Me.St{vs, bs})) -> L.Stays(L.Lo.code(l), n, Me.St{ws, cs}):
  match l h:
    case 0n _:
      {==}
    case 1n+_ h:
      stays(G.Group.slice(L.Lo.code(1n)), n, vs, ws, bs, cs, js, r, r2, j, k, {==}, {==}, Ko.loose(1n, js, fr), h)

def known(+h: L.Here, +vs: Vs(), +ws: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), +l: Like(bs, cs), +fr: Le.Yes(Ko.Free(Ko.Codes(), js)), +nb: {Bt.Numbers.has(js, G.Bank()) == False{} : Bool}, +nv: {Bt.Numbers.has(js, G.Vars()) == False{} : Bool}, k: L.Known(h, Me.St{vs, bs})) -> L.Known(h, Me.St{ws, cs}):
  match k:
    case Tuple{a, Tuple{b, Tuple{c, Tuple{d, e}}}}:
      (stays(L.Fixed.code(), L.Here.n(h), vs, ws, bs, cs, js, r, r2, j, l, {==}, {==}, Ko.codes.fixed(js, fr), a), (words(L.Here.l(h), L.Here.n(h), vs, ws, bs, cs, js, r, r2, j, l, fr, b),
        (T.sets.stay(vs, ws, js, G.Bank(), N.Other(L.Turn.r(L.Here.t(h))), r, nb, j, c), (T.sets.stay(vs, ws, js, G.Vars(), Gr.U(M.Turn.w(L.Here.t(h))), r, nv, j, d),
          Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, vs), List.length(&2, U32, M.Vars(L.Here.d(h))), Ko.long(vs, ws, js, j), e)))))

def asks(l: Nat, +tw: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Like(bs, cs)) -> Kn.Asks(l, tw, bs, cs):
  match l:
    case 0n:
      (zero(bs, cs, U32.add(Gr.U(Sl.Slice.links(tw)), G.At.ground()), k), two(bs, cs, 0, k))
    case 1n+_:
      Unit{}

# the answer to a question, when the value of the expression is the same
def put.at(m: Mu(), +vs: Vs(), +ws: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +r: Le.Room(vs), +r2: Le.Room(ws)) -> {L.Asked(Maybe.bind(&2, U32, Me.St, m, z => Some{Me.St{Me.With(U32, ws, G.T(), 0, z), cs}})) == L.Asked(Maybe.bind(&2, U32, Me.St, m, z => Some{Me.St{Me.With(U32, vs, G.T(), 0, z), bs}})) : U32}:
  match m:
    case None{}:
      {==}
    case Some{+z}:
      Equal.cong(Mu(), U32, a => Maybe.default(&2, U32, a, 0), Me.At(U32, Me.With(U32, ws, G.T(), 0, z), G.T(), 0), Me.At(U32, Me.With(U32, vs, G.T(), 0, z), G.T(), 0),
        Equal.trans(Mu(), Me.At(U32, Me.With(U32, ws, G.T(), 0, z), G.T(), 0), Some{z}, Me.At(U32, Me.With(U32, vs, G.T(), 0, z), G.T(), 0), Le.with.same(ws, G.T(), 0, z, Le.there(ws, G.T(), r2, {==})), Equal.sym(Mu(), Me.At(U32, Me.With(U32, vs, G.T(), 0, z), G.T(), 0), Some{z}, Le.with.same(vs, G.T(), 0, z, Le.there(vs, G.T(), r, {==})))))

def sound(+n: U32, +vs: Vs(), +ws: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), +l: Like(bs, cs), +f: Le.Yes(Ls.Far(Pv.Word0(), js)), h: L.Sound(n, Me.St{vs, bs})) -> L.Sound(n, Me.St{ws, cs}):
  +a = Me.Exp.eval(Pv.Word0(), n, vs, bs)
  +b = Me.Exp.eval(Pv.Word0(), n, ws, cs)
  Equal.trans(Bool, L.Is(Sh.Exp.at{0, G.K(0)}, n, Me.St{ws, cs}), U32.is_ne(L.Asked(Maybe.bind(&2, U32, Me.St, a, z => Some{Me.St{Me.With(U32, ws, G.T(), 0, z), cs}})), 0), False{},
    Equal.cong(Mu(), Bool, m => U32.is_ne(L.Asked(Maybe.bind(&2, U32, Me.St, m, z => Some{Me.St{Me.With(U32, ws, G.T(), 0, z), cs}})), 0), b, a, Ls.same(Pv.Word0(), n, vs, bs, ws, cs, js, r, j, f, {==}, reads(Pv.Word0(), n, vs, bs, cs, l, {==}))),
    Equal.trans(Bool, U32.is_ne(L.Asked(Maybe.bind(&2, U32, Me.St, a, z => Some{Me.St{Me.With(U32, ws, G.T(), 0, z), cs}})), 0), L.Is(Sh.Exp.at{0, G.K(0)}, n, Me.St{vs, bs}), False{},
      Equal.cong(U32, Bool, a => U32.is_ne(a, 0), L.Asked(Maybe.bind(&2, U32, Me.St, a, z => Some{Me.St{Me.With(U32, ws, G.T(), 0, z), cs}})), L.Ask(Sh.Exp.at{0, G.K(0)}, n, Me.St{vs, bs}), put.at(a, vs, ws, bs, cs, r, r2)), h))

# The links
# ---------

def link.is(+two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +i: U32, +x: U32, +k: Like(bs, cs), h: S.Link.is(bs, two, i, x)) -> S.Link.is(cs, two, i, x):
  Equal.trans(Mu(), S.Link(cs, two, i), S.Link(bs, two, i), Some{x}, zero(bs, cs, U32.add(Gr.U(Sl.Slice.links(two)), i), k), h)

# u: what the lane sees in cs
def lane.link(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +u: Mm.Buffers, +i: Nat, +q: U32, +x: U32, +sm: Sw.Small(two), +k: Like(bs, cs), +hi: Li.Le(1n+i, 128n), +e: {Gr.U(i) == q : U32}, +uw: S.View.of(cs, l, two, u), h: N.Lane.link(bs, two, l, q, x)) -> N.Lane.link(cs, two, l, q, x):
  match sm h:
    case Tuple{+f, _} Tuple{+v, Tuple{+vw, +a}}:
      +p = {Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i))) : U32}
      (u, (uw, (%e : S.Link.is(u, two, _, x);
        Sw.slot.link(cs, l, two, u, i, x, f, hi, uw, Equal.trans(Mu(), Me.Read(cs, 0, p), Me.Read(bs, 0, p), Some{x}, zero(bs, cs, p, k), Sw.link.slot(bs, l, two, v, i, x, f, vw, (%Equal.sym(U32, Gr.U(i), q, e) : S.Link.is(v, two, _, x); a)))))))

def alone(l: Nat, +tw: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Like(bs, cs), h: L.Alone(l, tw, bs)) -> L.Alone(l, tw, cs):
  match l h:
    case 0n h:
      link.is(tw, bs, cs, G.At.echo(), 0, k, h)
    case 1n+_ _:
      Unit{}

def busy.zero(+tw: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Like(bs, cs), h: Gc.Alt(S.Link.is(bs, tw, G.At.park(), 0), S.Link.is(bs, tw, 17, 1))) -> Gc.Alt(S.Link.is(cs, tw, G.At.park(), 0), S.Link.is(cs, tw, 17, 1)):
  match h:
    case Inl{a}:
      Inl{link.is(tw, bs, cs, G.At.park(), 0, k, a)}
    case Inr{a}:
      Inr{link.is(tw, bs, cs, 17, 1, k, a)}

def busy.at(l: Nat, +tw: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +u: Mm.Buffers, +sm: Sw.Small(tw), +k: Like(bs, cs), uw: S.View.of(cs, l, tw, u), h: L.Either.lane(l, Gc.Alt(S.Link.is(bs, tw, G.At.park(), 0), S.Link.is(bs, tw, 17, 1)), N.Lane.link(bs, tw, l, 17, 1))) ->
  L.Either.lane(l, Gc.Alt(S.Link.is(cs, tw, G.At.park(), 0), S.Link.is(cs, tw, 17, 1)), N.Lane.link(cs, tw, l, 17, 1)):
  match l uw h:
    case 0n _ h:
      busy.zero(tw, bs, cs, k, h)
    case 1n+(+p) +uw h:
      lane.link(bs, cs, tw, 1n+p, u, 17n, 17, 1, sm, k, {==}, {==}, uw, h)

def busy(+h: L.Here, +vs: Vs(), +ws: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +u: Mm.Buffers, +sm: Sw.Small(L.Here.two(h)), +k: Like(bs, cs), +uw: S.View.of(cs, L.Here.l(h), L.Here.two(h), u), b: L.Busy(h, Me.St{vs, bs})) -> L.Busy(h, Me.St{ws, cs}):
  busy.at(L.Here.l(h), L.Here.two(h), bs, cs, u, sm, k, uw, b)

# Together
# --------

# LEMMA. u: what the lane sees behind the operation
def vars(+h: L.Here, +vs: Vs(), +ws: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +u: Mm.Buffers, +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), +lk: Like(bs, cs), +sm: Sw.Small(L.Here.two(h)), +uw: S.View.of(cs, L.Here.l(h), L.Here.two(h), u), cl: Pv.Clean(js), k: L.Knows(h, Me.St{vs, bs}), +st: S.Vars.has(vs, G.Stage(), 0), +rn: S.Vars.has(vs, Ma.Run(), 1), +ta: S.Vars.has(ws, G.Taken(), 0), +le: L.Learns(Me.St{ws, cs})) ->
  Lc.Lane.vars(h, Me.St{ws, cs}):
  match cl k:
    case Tuple{+fr, Tuple{_, Tuple{+nw, Tuple{_, Tuple{Tuple{+n1, Tuple{+n2, Tuple{+n3, Tuple{_, Tuple{+nb, Tuple{+nv, _}}}}}}, +f0}}}}} Tuple{a, Tuple{b, Tuple{c, Tuple{+fl, Tuple{_, Tuple{_, Tuple{_, Tuple{ep, Tuple{_, Tuple{so, Tuple{sd, al}}}}}}}}}}}:
      ((known(h, vs, ws, bs, cs, js, r, r2, j, lk, fr, nb, nv, a), lo(L.Here.l(h), L.Here.n(h), vs, ws, bs, cs, js, r, r2, j, lk, fr, b)), (Kn.wants(L.Here.l(h), L.Here.two(h), Me.St{vs, bs}, Me.St{ws, cs}, js, r, j, nw, asks(L.Here.l(h), L.Here.two(h), bs, cs, lk), c),
        (T.sets.stay(vs, ws, js, G.Stage(), 0, r, n1, j, st), (T.sets.stay(vs, ws, js, Ma.Run(), 1, r, n2, j, rn), (T.sets.stay(vs, ws, js, G.Fail(), 0, r, n3, j, fl), (ta, (le, (lane.link(bs, cs, L.Here.two(h), L.Here.l(h), u, U32.to_nat(G.At.epoch()), G.At.epoch(), L.Turn.e(L.Here.t(h)), sm, lk, {==}, {==}, uw, ep), (so, (sound(L.Here.n(h), vs, ws, bs, cs, js, r, r2, j, lk, f0, sd), alone(L.Here.l(h), L.Here.two(h), bs, cs, lk, al)))))))))))

def phase(+n: U32, +vs: Vs(), +ws: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), +k: Like(bs, cs), +f: Le.Yes(Ls.Clear(G.Group.slice(L.Phase.code()), js)), h: L.Stays(L.Phase.code(), n, Me.St{vs, bs})) -> L.Stays(L.Phase.code(), n, Me.St{ws, cs}):
  stays(G.Group.slice(L.Phase.code()), n, vs, ws, bs, cs, js, r, r2, j, k, {==}, {==}, f, h)

# LEMMA. go: the rest c of the pass from the operation is the whole pass
def looks(+c: Sh.Code, +n: U32, +vs: Vs(), +ws: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), +k: Like(bs, cs), cl: Pv.Clean(js), ps: L.Stays(L.Phase.code(), n, Me.St{vs, bs}), +ag: S.Vars.has(vs, G.Again(), 0), +rn: S.Vars.has(vs, Ma.Run(), 1), +go: {L.Run(Pa.Pass(), n, Me.St{vs, bs}) == L.Does(c, n, Me.St{ws, cs}) : Maybe<&2, Me.St>}, wa: L.Watches(n, Me.St{vs, bs})) -> Lc.Looks.by(c, n, Me.St{ws, cs}):
  match cl wa:
    case Tuple{_, Tuple{+f, Tuple{_, Tuple{Tuple{+e1, Tuple{+e2, Tuple{+e3, Tuple{+e4, _}}}}, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{+n4, _}}}}, _}}}}} Tuple{+i, Tuple{+y, Tuple{pa, Tuple{to, Tuple{a, Tuple{b, Tuple{c1, d}}}}}}}:
      Inr{(T.sets.stay(vs, ws, js, G.Again(), 0, r, n4, j, ag), Inr{((i, (y, (Me.St{vs, bs}, (pa, ((1, (rn, {==})), (go, (to, (Kn.same.var(y, Me.St{vs, bs}, Me.St{ws, cs}, js, G.Ent(), r, j, e1, a), (Kn.same.var(y, Me.St{vs, bs}, Me.St{ws, cs}, js, G.Fc(), r, j, e2, b), (Kn.same.var(y, Me.St{vs, bs}, Me.St{ws, cs}, js, G.Watch(), r, j, e3, c1), Kn.same.var(y, Me.St{vs, bs}, Me.St{ws, cs}, js, G.Phase(), r, j, e4, d))))))))))), phase(n, vs, ws, bs, cs, js, r, r2, j, k, f, ps))})}
