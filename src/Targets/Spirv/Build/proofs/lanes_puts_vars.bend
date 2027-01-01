# The lane behind the operation, when its slice is as before
# ==========================================================
# A jump that writes nothing before the end of its turn: behind the operation only the variables js are other ones, and each word is as before (./lanes_puts_kept.bend). js has none of the words of the state (Clean). So LEMMA vars: what the lane knows still holds (Lane.vars and Busy of ./lanes_lane_call.bend), and LEMMA looks: the lane looked at its entries as many passes ago as the clause says.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/group.bend as Sl
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_jumps.bend as J
import ./lanes_jump_steps.bend as Js
import ./lanes_on_view.bend as V
import ./lanes_pass_behind.bend as Bh
import ./lanes_pops_turn.bend as Pt
import ./lanes_puts_kept.bend as Pk
import ./lanes_known_on.bend as Ko
import ./lanes_knows_on.bend as Kn
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_stays.bend as Ls
import ./lanes_steps.bend as T

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def Others() -> Vs():
  [G.Stage(), Ma.Run(), G.Fail(), G.Again(), G.Bank(), G.Vars()]

# the status, as the lane asks for it
def Word0() -> Sh.Exp:
  Ma.Lane.exp(~(b => i => G.Group.index(b, i)), Sh.Exp.at{0, G.K(0)})

def Clean(+js: Vs()) -> Data:
  Gc.And(Le.Yes(Ko.Free(Ko.Codes(), js)), Gc.And(Le.Yes(Ls.Clear(G.Group.slice(L.Phase.code()), js)), Gc.And(Kn.Nos(Kn.Wants.vars(), js), Gc.And(Kn.Nos(Kn.Watch.vars(), js), Gc.And(Kn.Nos(Others(), js), Le.Yes(Ls.Far(Word0(), js)))))))

# The same words
# --------------

# the pass that led there, up to its operation (Four of ./lanes_jump_steps.bend)
type Way is Data:
  Way{n: U32, vs: Vs(), v: Mm.Buffers, xs: Vs(), c: U32, g: U32, a: U32, ws: Vs(), ps: Vs(), start: U32, size: Nat}

# bs: before the pass; cs: behind the operation
def Near(w: Way, +o: Bh.Jump, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  match w:
    case Way{+n, +vs, +v, +xs, +c, +g, +a, +ws, +ps, +start, +size}:
      Gc.And(Gc.And(Pt.Long(xs), V.Sees(vs, v, bs, start, size)), Gc.And(Js.Four(o, vs, v, xs, c, g, a, ws, v, ps), Gc.And({Lc.Behind(n, Me.St{vs, bs}) == Me.St{ps, cs} : Me.St}, V.Sees(ps, v, cs, start, size))))

def word(w: Way, +o: Bh.Jump, +bs: Mm.Buffers, +cs: Mm.Buffers, h: Near(w, o, bs, cs), +b: U32, +q: U32, +ok: Le.Yes(Sc.Buffer.is_known(b))) -> {Me.Read(cs, b, q) == Me.Read(bs, b, q) : Mu()}:
  match w h:
    case Way{+n, +vs, +v, +xs, +c, +g, +a, +ws, +ps, +start, +size} Tuple{Tuple{+lx, +s}, Tuple{+f, Tuple{+e, +s4}}}:
      Pk.same(o, n, vs, v, bs, xs, c, g, a, ws, ps, start, size, lx, s, f, cs, e, s4, b, q, ok)

# e reads only the buffers of the lane
def Known(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.at{b, x}:
      Sc.Buffer.is_known(b) && Known(x)
    case Sh.Exp.op{_, x, y}:
      Known(x) && Known(y)
    case Sh.Exp.ones{x}:
      Known(x)
    case Sh.Exp.pick{t, x, y}:
      Known(t) && (Known(x) && Known(y))
    case _:
      True{}

def Known.all(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.set{_, e, d}:
      Known(e) && Known.all(d)
    case _:
      True{}

def at(m: Mu(), +w: Way, +o: Bh.Jump, +bs: Mm.Buffers, +cs: Mm.Buffers, +h: Near(w, o, bs, cs), +b: U32, +ok: Le.Yes(Sc.Buffer.is_known(b))) -> {Maybe.bind(&2, U32, U32, m, j => Me.Read(cs, b, j)) == Maybe.bind(&2, U32, U32, m, j => Me.Read(bs, b, j)) : Mu()}:
  match m:
    case None{}:
      {==}
    case Some{+j}:
      word(w, o, bs, cs, h, b, j, ok)

def reads(e: Sh.Exp, +n: U32, +vs: Vs(), +w: Way, +o: Bh.Jump, +bs: Mm.Buffers, +cs: Mm.Buffers, +h: Near(w, o, bs, cs), +ok: Le.Yes(Known(e))) -> Ls.Reads(e, n, vs, bs, cs):
  match e ok:
    case Sh.Exp.at{+b, +x} +ok:
      (reads(x, n, vs, w, o, bs, cs, h, K.and.r(Sc.Buffer.is_known(b), Known(x), ok)), at(Me.Exp.eval(x, n, vs, bs), w, o, bs, cs, h, b, K.and.l(Sc.Buffer.is_known(b), Known(x), ok)))
    case Sh.Exp.op{_, +x, +y} +ok:
      (reads(x, n, vs, w, o, bs, cs, h, K.and.l(Known(x), Known(y), ok)), reads(y, n, vs, w, o, bs, cs, h, K.and.r(Known(x), Known(y), ok)))
    case Sh.Exp.ones{x} ok:
      reads(x, n, vs, w, o, bs, cs, h, ok)
    case Sh.Exp.pick{+t, +x, +y} +ok:
      +k = {K.and.r(Known(t), Known(x) && Known(y), ok) : Le.Yes(Known(x) && Known(y))}
      (reads(t, n, vs, w, o, bs, cs, h, K.and.l(Known(t), Known(x) && Known(y), ok)), (reads(x, n, vs, w, o, bs, cs, h, K.and.l(Known(x), Known(y), k)), reads(y, n, vs, w, o, bs, cs, h, K.and.r(Known(x), Known(y), k))))
    case Sh.Exp.k{_} _:
      Unit{}
    case Sh.Exp.var{_} _:
      Unit{}
    case Sh.Exp.lane{} _:
      Unit{}

def all(c: Sh.Code, +n: U32, +vs: Vs(), +w: Way, +o: Bh.Jump, +bs: Mm.Buffers, +cs: Mm.Buffers, +h: Near(w, o, bs, cs), +ok: Le.Yes(Known.all(c))) -> Ls.Reads.all(c, n, vs, bs, cs):
  match c ok:
    case Sh.Code.set{_, +e, +d} +ok:
      (reads(e, n, vs, w, o, bs, cs, h, K.and.l(Known(e), Known.all(d), ok)), all(d, n, vs, w, o, bs, cs, h, K.and.r(Known(e), Known.all(d), ok)))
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

def stays(+c: Sh.Code, +n: U32, +vs: Vs(), +ws: Vs(), +w: Way, +o: Bh.Jump, +bs: Mm.Buffers, +cs: Mm.Buffers, +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), +ok: Le.Yes(Ls.Once(c)), +f: Le.Yes(Ls.Clear(c, js)), +kn: Le.Yes(Known.all(c)), +k: Near(w, o, bs, cs), h: {Ls.Run(c, n, vs, bs) == Some{Me.St{vs, bs}} : Ls.Ends()}) -> {Ls.Run(c, n, ws, cs) == Some{Me.St{ws, cs}} : Ls.Ends()}:
  Ls.stays(c, n, vs, bs, ws, cs, js, r, r2, j, ok, f, all(c, n, vs, w, o, bs, cs, k, kn), h)

# What a view says of the slice
# -----------------------------

def words.to(n: Nat, +v: Mm.Buffers, +start: U32, +w: Way, +o: Bh.Jump, +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Near(w, o, bs, cs), h: Sc.Words.same(n, v, bs, start)) -> Sc.Words.same(n, v, cs, start):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{+a, b}:
      (Equal.trans(Mu(), Me.Read(v, 0, Gr.U(p)), Me.Read(bs, 0, U32.add(start, Gr.U(p))), Me.Read(cs, 0, U32.add(start, Gr.U(p))), a, Equal.sym(Mu(), Me.Read(cs, 0, U32.add(start, Gr.U(p))), Me.Read(bs, 0, U32.add(start, Gr.U(p))), word(w, o, bs, cs, k, 0, U32.add(start, Gr.U(p)), {==}))), words.to(p, v, start, w, o, bs, cs, k, b))

def buffer(+v: Mm.Buffers, +y: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +a: Sc.Buffer.same(v, bs, b), +c: Sc.Buffer.same(y, bs, b), +d: Sc.Buffer.same(y, cs, b)) -> Sc.Buffer.same(v, cs, b):
  Equal.trans(Mb(), Mm.Buffers.at(v, b), Mm.Buffers.at(bs, b), Mm.Buffers.at(cs, b), a, Equal.trans(Mb(), Mm.Buffers.at(bs, b), Mm.Buffers.at(y, b), Mm.Buffers.at(cs, b), Equal.sym(Mb(), Mm.Buffers.at(y, b), Mm.Buffers.at(bs, b), c), d))

def shared(w: Way, +v: Mm.Buffers, +o: Bh.Jump, +bs: Mm.Buffers, +cs: Mm.Buffers, h: Near(w, o, bs, cs), a: Sc.Shared.same(v, bs)) -> Sc.Shared.same(v, cs):
  match w h a:
    case Way{+n, +vs, +y, +xs, +c, +g, +a, +ws, +ps, +start, +size} Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+y1, Tuple{+y2, +y3}}}}}}}, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+z1, Tuple{+z2, +z3}}}}}}}}} Tuple{+a1, Tuple{+a2, +a3}}:
      (buffer(v, y, bs, cs, 1, a1, y1, z1), (buffer(v, y, bs, cs, 2, a2, y2, z2), buffer(v, y, bs, cs, 3, a3, y3, z3)))

def lane.link(+two: Nat, +l: Nat, +i: U32, +x: U32, +w: Way, +o: Bh.Jump, +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Near(w, o, bs, cs), h: N.Lane.link(bs, two, l, i, x)) -> N.Lane.link(cs, two, l, i, x):
  match h:
    case Tuple{+v, Tuple{Tuple{+a, Tuple{+b, +c}}, +e}}:
      (v, ((words.to(Sl.Slice.size(two), v, Gr.U(Nat.mul(l, Sl.Slice.size(two))), w, o, bs, cs, k, a), (b, shared(w, v, o, bs, cs, k, c))), e))

def link(+two: Nat, +i: U32, +x: U32, +w: Way, +o: Bh.Jump, +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Near(w, o, bs, cs), h: S.Link.is(bs, two, i, x)) -> S.Link.is(cs, two, i, x):
  Equal.trans(Mu(), S.Link(cs, two, i), S.Link(bs, two, i), Some{x}, word(w, o, bs, cs, k, 0, U32.add(Gr.U(Sl.Slice.links(two)), i), {==}), h)

def alone(l: Nat, +two: Nat, +w: Way, +o: Bh.Jump, +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Near(w, o, bs, cs), h: L.Alone(l, two, bs)) -> L.Alone(l, two, cs):
  match l h:
    case 0n h:
      link(two, G.At.echo(), 0, w, o, bs, cs, k, h)
    case 1n+_ _:
      Unit{}

def busy.of(l: Nat, +two: Nat, +w: Way, +o: Bh.Jump, +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Near(w, o, bs, cs), h: L.Either.lane(l, Gc.Alt(S.Link.is(bs, two, G.At.park(), 0), S.Link.is(bs, two, 17, 1)), N.Lane.link(bs, two, l, 17, 1))) -> L.Either.lane(l, Gc.Alt(S.Link.is(cs, two, G.At.park(), 0), S.Link.is(cs, two, 17, 1)), N.Lane.link(cs, two, l, 17, 1)):
  match l h:
    case 0n Inl{a}:
      Inl{link(two, G.At.park(), 0, w, o, bs, cs, k, a)}
    case 0n Inr{a}:
      Inr{link(two, 17, 1, w, o, bs, cs, k, a)}
    case 1n+(+i) a:
      lane.link(two, 1n+i, 17, 1, w, o, bs, cs, k, a)

# LEMMA: the lane is as busy as before
def busy(+h: L.Here, +vs: Vs(), +ws: Vs(), +w: Way, +o: Bh.Jump, +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Near(w, o, bs, cs), b: L.Busy(h, Me.St{vs, bs})) -> L.Busy(h, Me.St{ws, cs}):
  busy.of(L.Here.l(h), L.Here.two(h), w, o, bs, cs, k, b)

# What the lane knows
# -------------------

def words0(+js: Vs(), +f: Le.Yes(Ko.Free(Ko.Codes(), js))) -> Le.Yes(Ls.Clear(G.Group.slice(L.Words.code(0n)), js)):
  K.and.l(Ls.Clear(G.Group.slice(L.Words.code(0n)), js), Ko.Free([G.Group.slice(L.Words.code(1n)), G.Group.slice(L.Lo.code(1n))], js), Ko.codes.rest(js, f))

def words1(+js: Vs(), +f: Le.Yes(Ko.Free(Ko.Codes(), js))) -> Le.Yes(Ls.Clear(G.Group.slice(L.Words.code(1n)), js)):
  K.and.l(Ls.Clear(G.Group.slice(L.Words.code(1n)), js), Ko.Free([G.Group.slice(L.Lo.code(1n))], js), Ko.codes.last(js, f))

def words(l: Nat, +n: U32, +vs: Vs(), +ws: Vs(), +w: Way, +o: Bh.Jump, +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Near(w, o, bs, cs), +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), +fr: Le.Yes(Ko.Free(Ko.Codes(), js)), h: L.Stays(L.Words.code(l), n, Me.St{vs, bs})) -> L.Stays(L.Words.code(l), n, Me.St{ws, cs}):
  match l h:
    case 0n h:
      stays(G.Group.slice(L.Words.code(0n)), n, vs, ws, w, o, bs, cs, js, r, r2, j, {==}, words0(js, fr), {==}, k, h)
    case 1n+_ h:
      stays(G.Group.slice(L.Words.code(1n)), n, vs, ws, w, o, bs, cs, js, r, r2, j, {==}, words1(js, fr), {==}, k, h)

def lo(l: Nat, +n: U32, +vs: Vs(), +ws: Vs(), +w: Way, +o: Bh.Jump, +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Near(w, o, bs, cs), +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), +fr: Le.Yes(Ko.Free(Ko.Codes(), js)), h: L.Stays(L.Lo.code(l), n, Me.St{vs, bs})) -> L.Stays(L.Lo.code(l), n, Me.St{ws, cs}):
  match l h:
    case 0n _:
      {==}
    case 1n+_ h:
      stays(G.Group.slice(L.Lo.code(1n)), n, vs, ws, w, o, bs, cs, js, r, r2, j, {==}, Ko.loose(1n, js, fr), {==}, k, h)

def known(+h: L.Here, +vs: Vs(), +ws: Vs(), +w: Way, +o: Bh.Jump, +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Near(w, o, bs, cs), +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), +fr: Le.Yes(Ko.Free(Ko.Codes(), js)), +nb: {Bt.Numbers.has(js, G.Bank()) == False{} : Bool}, +nv: {Bt.Numbers.has(js, G.Vars()) == False{} : Bool}, kn: L.Known(h, Me.St{vs, bs})) -> L.Known(h, Me.St{ws, cs}):
  match kn:
    case Tuple{a, Tuple{b, Tuple{c, Tuple{d, e}}}}:
      (stays(L.Fixed.code(), L.Here.n(h), vs, ws, w, o, bs, cs, js, r, r2, j, {==}, Ko.codes.fixed(js, fr), {==}, k, a), (words(L.Here.l(h), L.Here.n(h), vs, ws, w, o, bs, cs, k, js, r, r2, j, fr, b),
        (T.sets.stay(vs, ws, js, G.Bank(), N.Other(L.Turn.r(L.Here.t(h))), r, nb, j, c), (T.sets.stay(vs, ws, js, G.Vars(), Gr.U(M.Turn.w(L.Here.t(h))), r, nv, j, d),
          Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, vs), List.length(&2, U32, M.Vars(L.Here.d(h))), Ko.long(vs, ws, js, j), e)))))

def asks(l: Nat, +tw: Nat, +w: Way, +o: Bh.Jump, +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Near(w, o, bs, cs)) -> Kn.Asks(l, tw, bs, cs):
  match l:
    case 0n:
      (word(w, o, bs, cs, k, 0, U32.add(Gr.U(Sl.Slice.links(tw)), G.At.ground()), {==}), word(w, o, bs, cs, k, 2, 0, {==}))
    case 1n+_:
      Unit{}

# the answer to a question about the buffers alone
def put.at(m: Mu(), +vs: Vs(), +ws: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +r: Le.Room(vs), +r2: Le.Room(ws)) -> {L.Asked(Maybe.bind(&2, U32, Me.St, m, z => Some{Me.St{Me.With(U32, ws, G.T(), 0, z), cs}})) == L.Asked(Maybe.bind(&2, U32, Me.St, m, z => Some{Me.St{Me.With(U32, vs, G.T(), 0, z), bs}})) : U32}:
  match m:
    case None{}:
      {==}
    case Some{+z}:
      Equal.cong(Mu(), U32, a => Maybe.default(&2, U32, a, 0), Me.At(U32, Me.With(U32, ws, G.T(), 0, z), G.T(), 0), Me.At(U32, Me.With(U32, vs, G.T(), 0, z), G.T(), 0),
        Equal.trans(Mu(), Me.At(U32, Me.With(U32, ws, G.T(), 0, z), G.T(), 0), Some{z}, Me.At(U32, Me.With(U32, vs, G.T(), 0, z), G.T(), 0), Le.with.same(ws, G.T(), 0, z, Le.there(ws, G.T(), r2, {==})), Equal.sym(Mu(), Me.At(U32, Me.With(U32, vs, G.T(), 0, z), G.T(), 0), Some{z}, Le.with.same(vs, G.T(), 0, z, Le.there(vs, G.T(), r, {==})))))

def sound(+n: U32, +vs: Vs(), +ws: Vs(), +w: Way, +o: Bh.Jump, +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Near(w, o, bs, cs), +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), +f: Le.Yes(Ls.Far(Word0(), js)), h: L.Sound(n, Me.St{vs, bs})) -> L.Sound(n, Me.St{ws, cs}):
  +a = Me.Exp.eval(Word0(), n, vs, bs)
  +b = Me.Exp.eval(Word0(), n, ws, cs)
  Equal.trans(Bool, L.Is(Sh.Exp.at{0, G.K(0)}, n, Me.St{ws, cs}), U32.is_ne(L.Asked(Maybe.bind(&2, U32, Me.St, a, z => Some{Me.St{Me.With(U32, ws, G.T(), 0, z), cs}})), 0), False{},
    Equal.cong(Mu(), Bool, m => U32.is_ne(L.Asked(Maybe.bind(&2, U32, Me.St, m, z => Some{Me.St{Me.With(U32, ws, G.T(), 0, z), cs}})), 0), b, a, Ls.same(Word0(), n, vs, bs, ws, cs, js, r, j, f, {==}, reads(Word0(), n, vs, w, o, bs, cs, k, {==}))),
    Equal.trans(Bool, U32.is_ne(L.Asked(Maybe.bind(&2, U32, Me.St, a, z => Some{Me.St{Me.With(U32, ws, G.T(), 0, z), cs}})), 0), L.Is(Sh.Exp.at{0, G.K(0)}, n, Me.St{vs, bs}), False{},
      Equal.cong(U32, Bool, a => U32.is_ne(a, 0), L.Asked(Maybe.bind(&2, U32, Me.St, a, z => Some{Me.St{Me.With(U32, ws, G.T(), 0, z), cs}})), L.Ask(Sh.Exp.at{0, G.K(0)}, n, Me.St{vs, bs}), put.at(a, vs, ws, bs, cs, r, r2)), h))

# LEMMA. vs: before the pass; ws: behind the operation
def vars(+h: L.Here, +vs: Vs(), +ws: Vs(), +w: Way, +o: Bh.Jump, +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Near(w, o, bs, cs), +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), cl: Clean(js), kn: L.Knows(h, Me.St{vs, bs}), +st: S.Vars.has(vs, G.Stage(), 0), +rn: S.Vars.has(vs, Ma.Run(), 1), +ta: S.Vars.has(ws, G.Taken(), 0), +le: L.Learns(Me.St{ws, cs})) -> Lc.Lane.vars(h, Me.St{ws, cs}):
  match cl kn:
    case Tuple{+fr, Tuple{_, Tuple{+nw, Tuple{_, Tuple{Tuple{+n1, Tuple{+n2, Tuple{+n3, Tuple{_, Tuple{+nb, Tuple{+nv, _}}}}}}, +f0}}}}} Tuple{a, Tuple{b, Tuple{c, Tuple{+fl, Tuple{_, Tuple{_, Tuple{_, Tuple{ep, Tuple{_, Tuple{so, Tuple{sd, al}}}}}}}}}}}:
      ((known(h, vs, ws, w, o, bs, cs, k, js, r, r2, j, fr, nb, nv, a), lo(L.Here.l(h), L.Here.n(h), vs, ws, w, o, bs, cs, k, js, r, r2, j, fr, b)), (Kn.wants(L.Here.l(h), L.Here.two(h), Me.St{vs, bs}, Me.St{ws, cs}, js, r, j, nw, asks(L.Here.l(h), L.Here.two(h), w, o, bs, cs, k), c),
        (T.sets.stay(vs, ws, js, G.Stage(), 0, r, n1, j, st), (T.sets.stay(vs, ws, js, Ma.Run(), 1, r, n2, j, rn), (T.sets.stay(vs, ws, js, G.Fail(), 0, r, n3, j, fl), (ta, (le, (lane.link(L.Here.two(h), L.Here.l(h), G.At.epoch(), L.Turn.e(L.Here.t(h)), w, o, bs, cs, k, ep), (so, (sound(L.Here.n(h), vs, ws, w, o, bs, cs, k, js, r, r2, j, f0, sd), alone(L.Here.l(h), L.Here.two(h), w, o, bs, cs, k, al)))))))))))

def phase(+n: U32, +vs: Vs(), +ws: Vs(), +w: Way, +o: Bh.Jump, +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Near(w, o, bs, cs), +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), +f: Le.Yes(Ls.Clear(G.Group.slice(L.Phase.code()), js)), h: L.Stays(L.Phase.code(), n, Me.St{vs, bs})) -> L.Stays(L.Phase.code(), n, Me.St{ws, cs}):
  stays(G.Group.slice(L.Phase.code()), n, vs, ws, w, o, bs, cs, js, r, r2, j, {==}, f, {==}, k, h)

# LEMMA. rn: the rest c of the pass from the operation is the whole pass
def looks(+c: Sh.Code, +n: U32, +vs: Vs(), +ws: Vs(), +w: Way, +o: Bh.Jump, +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Near(w, o, bs, cs), +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), cl: Clean(js), ps: L.Stays(L.Phase.code(), n, Me.St{vs, bs}), +ag: S.Vars.has(vs, G.Again(), 0), +rn: S.Vars.has(vs, Ma.Run(), 1), +go: {L.Run(Pa.Pass(), n, Me.St{vs, bs}) == L.Does(c, n, Me.St{ws, cs}) : Maybe<&2, Me.St>}, wa: L.Watches(n, Me.St{vs, bs})) -> Lc.Looks.by(c, n, Me.St{ws, cs}):
  match cl wa:
    case Tuple{_, Tuple{+f, Tuple{_, Tuple{Tuple{+e1, Tuple{+e2, Tuple{+e3, Tuple{+e4, _}}}}, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{+n4, _}}}}, _}}}}} Tuple{+i, Tuple{+y, Tuple{pa, Tuple{to, Tuple{a, Tuple{b, Tuple{c1, d}}}}}}}:
      Inr{(T.sets.stay(vs, ws, js, G.Again(), 0, r, n4, j, ag), Inr{((i, (y, (Me.St{vs, bs}, (pa, ((1, (rn, {==})), (go, (to, (Kn.same.var(y, Me.St{vs, bs}, Me.St{ws, cs}, js, G.Ent(), r, j, e1, a), (Kn.same.var(y, Me.St{vs, bs}, Me.St{ws, cs}, js, G.Fc(), r, j, e2, b), (Kn.same.var(y, Me.St{vs, bs}, Me.St{ws, cs}, js, G.Watch(), r, j, e3, c1), Kn.same.var(y, Me.St{vs, bs}, Me.St{ws, cs}, js, G.Phase(), r, j, e4, d))))))))))), phase(n, vs, ws, w, o, bs, cs, k, js, r, r2, j, f, ps))})}
