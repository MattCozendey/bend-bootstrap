import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/early_text.bend as E
import ../../Machine/proofs/early.bend as Ec
import ../../Link/proofs/state.bend as Ls
import ./lanes_now.bend as N
import ./lanes_links.bend as Ln

# How much memory a stop needs, in the words of the state
# =======================================================
#
# Early of ../../Machine/group.bend for the first lane, l is its number. The registers are words of the control of its view, the others are links. After it At.need has the pages that a stop needs. When the memory has not
# more, the lane is to ask the host (At.short is 1), or, after a refusal (3), it wishes a stop. Each other word of the buffers stays.

def Knows(+v: Mm.Buffers, +two: Nat, +top: U32, +hp: U32, +end: U32, +start: U32, +lim: U32, +all: U32, +used: U32, +base: U32, +many: U32, +ground: U32, +hole: U32, +piece: U32, +short: U32) -> Data:
  Gc.And(S.Control.is(v, 24, top), Gc.And(S.Control.is(v, 16, hp), Gc.And(S.Control.is(v, 18, end), Gc.And(S.Control.is(v, G.Reg.start(), start), Gc.And(S.Control.is(v, G.Reg.lim(), lim), Gc.And(S.Control.is(v, G.Pages.all(), all), Gc.And(S.Link.is(v, two, G.At.used(), used), Gc.And(S.Link.is(v, two, G.At.base(), base), Gc.And(S.Link.is(v, two, G.At.many(), many), Gc.And(S.Link.is(v, two, G.At.ground(), ground), Gc.And(S.Link.is(v, two, G.At.hole(), hole), S.Link.is(v, two, G.At.short(), short))))))))))))

# the word j of the buffer i is none that Early reads or writes: neither the machine word nor a link of its list
def Other(+two: Nat, +l: Nat, +i: U32, +j: U32) -> Data:
  R.Miss([V.Cell{0n, 24, Ar.Num{0}}, V.Cell{0n, 16, Ar.Num{0}}, V.Cell{0n, 18, Ar.Num{0}}, V.Cell{0n, G.Reg.start(), Ar.Num{0}}, V.Cell{0n, G.Reg.lim(), Ar.Num{0}}, V.Cell{0n, G.Pages.all(), Ar.Num{0}}, V.Cell{1n, G.At.used(), Ar.Num{0}}, V.Cell{1n, G.At.base(), Ar.Num{0}},
    V.Cell{1n, G.At.many(), Ar.Num{0}}, V.Cell{1n, G.At.ground(), Ar.Num{0}}, V.Cell{1n, G.At.hole(), Ar.Num{0}}, V.Cell{1n, G.At.need(), Ar.Num{0}}, V.Cell{1n, G.At.short(), Ar.Num{0}}, V.Cell{1n, G.At.full(), Ar.Num{0}}], E.Areas(Ln.Halves(two)), Ln.Start(l, two), i, j)

# little: a stop needs all pages that there are, or more; no: the host refused; new: it was not asked
def Wish(little: Bool, no: Bool, new: Bool) -> V.Facts():
  match little no new:
    case True{} True{} _:
      [V.Fact{G.Wish(), Ar.Num{1}}]
    case _ _ _:
      Nil{}

def Short(little: Bool, no: Bool, new: Bool, +short: U32) -> U32:
  match little no new:
    case True{} False{} True{}:
      1
    case _ _ _:
      short

def Asked(+little: Bool, +no: Bool, +new: Bool, +cs: Mm.Buffers, +two: Nat, +l: Nat, +need: U32, +short: U32) -> Data:
  Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, l, two, u), Gc.And(S.Link.is(u, two, G.At.need(), need), S.Link.is(u, two, G.At.short(), Short(little, no, new, short)))))

# STATEMENT. i and j: any other word
def Early.law() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+two: Nat -> @+l: Nat -> @+n: U32 -> @+v: Mm.Buffers -> @+top: U32 -> @+hp: U32 -> @+end: U32 -> @+start: U32 -> @+lim: U32 -> @+all: U32 -> @+used: U32 -> @+base: U32 -> @+many: U32 -> @+ground: U32 -> @+hole: U32 -> @+piece: U32 -> @+short: U32 -> @+i: U32 -> @+j: U32 -> Sw.Small(two) -> Ar.Areas.fine(E.Areas(Ln.Halves(two))) -> L.Room(vs) -> L.Has.all(V.Un(E.Facts(Ln.Start(l, two), piece), E.Areas(Ln.Halves(two))), vs) -> S.View.of(bs, l, two, v) -> Knows(v, two, top, hp, end, start, lim, all, used, base, many, ground, hole, piece, short) -> Other(two, l, i, j) ->
    Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(G.Group.slice(G.Early()), n, 0, 0, vs, bs) == Some{Me.St{L.Puts(V.Un(Wish(U32.is_ge(E.Need(top, hp, end, start, lim, all, used, base, many, ground, hole, piece), all), U32.is_eq(short, 3), U32.is_eq(short, 0)), E.Areas(Ln.Halves(two))), vs), cs}} : Maybe<&2, Me.St>}, Gc.And(Asked(U32.is_ge(E.Need(top, hp, end, start, lim, all, used, base, many, ground, hole, piece), all), U32.is_eq(short, 3), U32.is_eq(short, 0), cs, two, l, E.Need(top, hp, end, start, lim, all, used, base, many, ground, hole, piece), short), {Me.Read(cs, i, j) == Me.Read(bs, i, j) : Maybe<&2, U32>})))

# Its proof
# ---------

def reg(+bs: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +q: U32, +x: U32, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), h: S.Control.is(v, U32.add(0, q), x), +g: {Ar.Has(E.Areas(Ln.Halves(two)), 0n, q) == True{} : Bool}) -> V.Holds(0n, q, x, E.Areas(Ln.Halves(two)), Ln.Start(l, two), bs):
  (Sc.read.zero(v, bs, Ln.Start(l, two), Sl.Slice.size(two), U32.add(0, q), x, Ln.fits(two, sm), vw, h), g)

def asked(little: Bool, no: Bool, new: Bool, +cs: Mm.Buffers, +two: Nat, +l: Nat, +top: U32, +hp: U32, +end: U32, +start: U32, +lim: U32, +all: U32, +used: U32, +base: U32, +many: U32, +ground: U32, +hole: U32, +piece: U32, +need: U32, +short: U32, +full: U32, +sm: Sw.Small(two), +al: V.All(R.State.ps(E.After.of(little, no, new, top, hp, end, start, lim, all, used, base, many, ground, hole, piece, need, short, full)), E.Areas(Ln.Halves(two)), Ln.Start(l, two), cs), s: Sigma<&2, &2, Mm.Buffers, u => S.View.of(cs, l, two, u)>) ->
  Asked(little, no, new, cs, two, l, need, short):
  match little no new al s:
    case False{} _ _ +al Tuple{+u, +vw}:
      (u, (vw, (Ln.link([V.Cell{1n, 101, Ar.Num{need}}], cs, two, l, Ln.Halves(two), u, 101n, need, Ln.halves(two), sm, vw, {==}, (V.find(E.Words(top, hp, end, start, lim, all, used, base, many, ground, hole, piece, need, short, full), 1n, 101, Ar.Num{need}, E.Areas(Ln.Halves(two)), Ln.Start(l, two), cs, al, {==}), Unit{}), {==}), Ln.link([V.Cell{1n, 89, Ar.Num{short}}], cs, two, l, Ln.Halves(two), u, 89n, short, Ln.halves(two), sm, vw, {==}, (V.find(E.Words(top, hp, end, start, lim, all, used, base, many, ground, hole, piece, need, short, full), 1n, 89, Ar.Num{short}, E.Areas(Ln.Halves(two)), Ln.Start(l, two), cs, al, {==}), Unit{}), {==}))))
    case True{} True{} _ +al Tuple{+u, +vw}:
      (u, (vw, (Ln.link([V.Cell{1n, 101, Ar.Num{need}}], cs, two, l, Ln.Halves(two), u, 101n, need, Ln.halves(two), sm, vw, {==}, (V.find(E.Words(top, hp, end, start, lim, all, used, base, many, ground, hole, piece, need, short, full), 1n, 101, Ar.Num{need}, E.Areas(Ln.Halves(two)), Ln.Start(l, two), cs, al, {==}), Unit{}), {==}), Ln.link([V.Cell{1n, 89, Ar.Num{short}}], cs, two, l, Ln.Halves(two), u, 89n, short, Ln.halves(two), sm, vw, {==}, (V.find(E.Words(top, hp, end, start, lim, all, used, base, many, ground, hole, piece, need, short, full), 1n, 89, Ar.Num{short}, E.Areas(Ln.Halves(two)), Ln.Start(l, two), cs, al, {==}), Unit{}), {==}))))
    case True{} False{} True{} +al Tuple{+u, +vw}:
      (u, (vw, (Ln.link([V.Cell{1n, 101, Ar.Num{need}}], cs, two, l, Ln.Halves(two), u, 101n, need, Ln.halves(two), sm, vw, {==}, (V.find(E.Words(top, hp, end, start, lim, all, used, base, many, ground, hole, piece, need, 1, full), 1n, 101, Ar.Num{need}, E.Areas(Ln.Halves(two)), Ln.Start(l, two), cs, al, {==}), Unit{}), {==}), Ln.link([V.Cell{1n, 89, Ar.Num{1}}], cs, two, l, Ln.Halves(two), u, 89n, 1, Ln.halves(two), sm, vw, {==}, (V.find(E.Words(top, hp, end, start, lim, all, used, base, many, ground, hole, piece, need, 1, full), 1n, 89, Ar.Num{1}, E.Areas(Ln.Halves(two)), Ln.Start(l, two), cs, al, {==}), Unit{}), {==}))))
    case True{} False{} False{} +al Tuple{+u, +vw}:
      (u, (vw, (Ln.link([V.Cell{1n, 101, Ar.Num{need}}], cs, two, l, Ln.Halves(two), u, 101n, need, Ln.halves(two), sm, vw, {==}, (V.find(E.Words(top, hp, end, start, lim, all, used, base, many, ground, hole, piece, need, short, full), 1n, 101, Ar.Num{need}, E.Areas(Ln.Halves(two)), Ln.Start(l, two), cs, al, {==}), Unit{}), {==}), Ln.link([V.Cell{1n, 89, Ar.Num{short}}], cs, two, l, Ln.Halves(two), u, 89n, short, Ln.halves(two), sm, vw, {==}, (V.find(E.Words(top, hp, end, start, lim, all, used, base, many, ground, hole, piece, need, short, full), 1n, 89, Ar.Num{short}, E.Areas(Ln.Halves(two)), Ln.Start(l, two), cs, al, {==}), Unit{}), {==}))))

def wish(little: Bool, no: Bool, new: Bool, +top: U32, +hp: U32, +end: U32, +start: U32, +lim: U32, +all: U32, +used: U32, +base: U32, +many: U32, +ground: U32, +hole: U32, +piece: U32, +need: U32, +short: U32, +full: U32) -> {R.State.us(E.After.of(little, no, new, top, hp, end, start, lim, all, used, base, many, ground, hole, piece, need, short, full)) == Wish(little, no, new) : V.Facts()}:
  match little no new:
    case False{} _ _:
      {==}
    case True{} True{} _:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}

def open(z: R.State, +m: Maybe<&2, Me.St>, +vs: List<&2, U32>, +fs: V.Facts(), +bs: Mm.Buffers, +rs: Ar.Areas(), +s: U32, +i: U32, +j: U32, q: R.Ends(m, z, vs, fs, bs, rs, s, i, j)) ->
  Hp.Ex(Mm.Buffers, cs => Gc.And({m == Some{Me.St{L.Puts(V.Un(R.State.us(z), rs), vs), cs}} : Maybe<&2, Me.St>}, Gc.And(V.All(R.State.ps(z), rs, s, cs), K.P2({Me.Read(cs, i, j) == Me.Read(bs, i, j) : Maybe<&2, U32>}, {W.Size(cs, i) == W.Size(bs, i) : Maybe<&2, U32>})))):
  match z q:
    case R.State{_, _} Tuple{+cs, (run, ((_, (_, (_, al))), (_, k)))}:
      (cs, (run, (al, k)))

def St.bs(+bs: Mm.Buffers, m: Maybe<&2, Me.St>) -> Mm.Buffers:
  match m:
    case Some{Me.St{_, cs}}:
      cs
    case None{}:
      bs

# a run has one end
def sized(+m: Maybe<&2, Me.St>, +ws: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, e: {m == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, q: Hp.Ex(Mm.Buffers, ds => Gc.And({m == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, {W.Size(ds, 0) == W.Size(bs, 0) : Maybe<&2, U32>}))) -> {W.Size(cs, 0) == W.Size(bs, 0) : Maybe<&2, U32>}:
  match q:
    case (+ds, (run, k)):
      %Equal.cong(Maybe<&2, Me.St>, Mm.Buffers, z => St.bs(bs, z), Some{Me.St{ws, ds}}, Some{Me.St{ws, cs}}, Equal.trans(Maybe<&2, Me.St>, Some{Me.St{ws, ds}}, m, Some{Me.St{ws, cs}}, Equal.sym(Maybe<&2, Me.St>, m, Some{Me.St{ws, ds}}, run), e)) : {W.Size(_, 0) == W.Size(bs, 0) : Maybe<&2, U32>}
      k

def size.of(z: R.State, +m: Maybe<&2, Me.St>, +vs: List<&2, U32>, +fs: V.Facts(), +bs: Mm.Buffers, +rs: Ar.Areas(), +s: U32, +j: U32, q: R.Ends(m, z, vs, fs, bs, rs, s, 0, j)) -> Hp.Ex(Mm.Buffers, ds => Gc.And({m == Some{Me.St{L.Puts(V.Un(R.State.us(z), rs), vs), ds}} : Maybe<&2, Me.St>}, {W.Size(ds, 0) == W.Size(bs, 0) : Maybe<&2, U32>})):
  match z q:
    case R.State{_, _} Tuple{+cs, (run, (_, (_, (_, k))))}:
      (cs, (run, k))

def ended(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +n: U32, +v: Mm.Buffers, +top: U32, +hp: U32, +end: U32, +start: U32, +lim: U32, +all: U32, +used: U32, +base: U32, +many: U32, +ground: U32, +hole: U32, +piece: U32, +short: U32, +i: U32, +j: U32, +old: U32, +full: U32, size: @+cs: Mm.Buffers -> {Me.Code.run(G.Group.slice(G.Early()), n, 0, 0, vs, bs) == Some{Me.St{L.Puts(V.Un(R.State.us(E.After(top, hp, end, start, lim, all, used, base, many, ground, hole, piece, short, full)), E.Areas(Ln.Halves(two))), vs), cs}} : Maybe<&2, Me.St>} -> {W.Size(cs, 0) == W.Size(bs, 0) : Maybe<&2, U32>}, +sm: Sw.Small(two), +fi: Ar.Areas.fine(E.Areas(Ln.Halves(two))), +r: L.Room(vs), +ha: L.Has.all(V.Un(E.Facts(Ln.Start(l, two), piece), E.Areas(Ln.Halves(two))), vs), +vw: S.View.of(bs, l, two, v), +kn: Knows(v, two, top, hp, end, start, lim, all, used, base, many, ground, hole, piece, short), +mi: Other(two, l, i, j), q: Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(G.Group.slice(G.Early()), n, 0, 0, vs, bs) == Some{Me.St{L.Puts(V.Un(R.State.us(E.After(top, hp, end, start, lim, all, used, base, many, ground, hole, piece, short, full)), E.Areas(Ln.Halves(two))), vs), cs}} : Maybe<&2, Me.St>}, Gc.And(V.All(R.State.ps(E.After(top, hp, end, start, lim, all, used, base, many, ground, hole, piece, short, full)), E.Areas(Ln.Halves(two)), Ln.Start(l, two), cs), K.P2({Me.Read(cs, i, j) == Me.Read(bs, i, j) : Maybe<&2, U32>}, {W.Size(cs, i) == W.Size(bs, i) : Maybe<&2, U32>}))))) ->
  Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(G.Group.slice(G.Early()), n, 0, 0, vs, bs) == Some{Me.St{L.Puts(V.Un(Wish(U32.is_ge(E.Need(top, hp, end, start, lim, all, used, base, many, ground, hole, piece), all), U32.is_eq(short, 3), U32.is_eq(short, 0)), E.Areas(Ln.Halves(two))), vs), cs}} : Maybe<&2, Me.St>}, Gc.And(Asked(U32.is_ge(E.Need(top, hp, end, start, lim, all, used, base, many, ground, hole, piece), all), U32.is_eq(short, 3), U32.is_eq(short, 0), cs, two, l, E.Need(top, hp, end, start, lim, all, used, base, many, ground, hole, piece), short), {Me.Read(cs, i, j) == Me.Read(bs, i, j) : Maybe<&2, U32>}))):
  match q:
    case (+cs, (+run, (+al, (+kr, _)))):
      (cs, ((%wish(U32.is_ge(E.Need(top, hp, end, start, lim, all, used, base, many, ground, hole, piece), all), U32.is_eq(short, 3), U32.is_eq(short, 0), top, hp, end, start, lim, all, used, base, many, ground, hole, piece, E.Need(top, hp, end, start, lim, all, used, base, many, ground, hole, piece), short, full) : {Me.Code.run(G.Group.slice(G.Early()), n, 0, 0, vs, bs) == Some{Me.St{L.Puts(V.Un(_, E.Areas(Ln.Halves(two))), vs), cs}} : Maybe<&2, Me.St>}; run), (asked(U32.is_ge(E.Need(top, hp, end, start, lim, all, used, base, many, ground, hole, piece), all), U32.is_eq(short, 3), U32.is_eq(short, 0), cs, two, l, top, hp, end, start, lim, all, used, base, many, ground, hole, piece, E.Need(top, hp, end, start, lim, all, used, base, many, ground, hole, piece), short, full, sm, al, Sw.view.move(l, two, v, bs, cs, sm, vw, size(cs)(run))), kr)))

def early.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +n: U32, +v: Mm.Buffers, +top: U32, +hp: U32, +end: U32, +start: U32, +lim: U32, +all: U32, +used: U32, +base: U32, +many: U32, +ground: U32, +hole: U32, +piece: U32, +short: U32, +i: U32, +j: U32, +sm: Sw.Small(two), +fi: Ar.Areas.fine(E.Areas(Ln.Halves(two))), +r: L.Room(vs), +ha: L.Has.all(V.Un(E.Facts(Ln.Start(l, two), piece), E.Areas(Ln.Halves(two))), vs), +vw: S.View.of(bs, l, two, v), +kn: Knows(v, two, top, hp, end, start, lim, all, used, base, many, ground, hole, piece, short), +mi: Other(two, l, i, j), m101: Sigma<&2, &2, U32, x => S.Link.is(v, two, Gr.U(101n), x)>, m87: Sigma<&2, &2, U32, x => S.Link.is(v, two, Gr.U(87n), x)>) ->
  Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(G.Group.slice(G.Early()), n, 0, 0, vs, bs) == Some{Me.St{L.Puts(V.Un(Wish(U32.is_ge(E.Need(top, hp, end, start, lim, all, used, base, many, ground, hole, piece), all), U32.is_eq(short, 3), U32.is_eq(short, 0)), E.Areas(Ln.Halves(two))), vs), cs}} : Maybe<&2, Me.St>}, Gc.And(Asked(U32.is_ge(E.Need(top, hp, end, start, lim, all, used, base, many, ground, hole, piece), all), U32.is_eq(short, 3), U32.is_eq(short, 0), cs, two, l, E.Need(top, hp, end, start, lim, all, used, base, many, ground, hole, piece), short), {Me.Read(cs, i, j) == Me.Read(bs, i, j) : Maybe<&2, U32>}))):
  match kn m101 m87:
    case Tuple{+r0, Tuple{+r1, Tuple{+r2, Tuple{+r3, Tuple{+r4, Tuple{+r5, Tuple{+k80, Tuple{+k54, Tuple{+k55, Tuple{+k124, Tuple{+k125, +k89}}}}}}}}}}} Tuple{+old, +h101} Tuple{+full, +h87}:
      ended(vs, bs, two, l, n, v, top, hp, end, start, lim, all, used, base, many, ground, hole, piece, short, i, j, old, full, +cs => e => sized(Me.Code.run(G.Group.slice(G.Early()), n, 0, 0, vs, bs), L.Puts(V.Un(R.State.us(E.After(top, hp, end, start, lim, all, used, base, many, ground, hole, piece, short, full)), E.Areas(Ln.Halves(two))), vs), bs, cs, e, size.of(E.After(top, hp, end, start, lim, all, used, base, many, ground, hole, piece, short, full), Me.Code.run(G.Group.slice(G.Early()), n, 0, 0, vs, bs), vs, E.Facts(Ln.Start(l, two), piece), bs, E.Areas(Ln.Halves(two)), Ln.Start(l, two), Ar.Addr(E.Areas(Ln.Halves(two)), Ln.Start(l, two), 1n, 47), Ec.proven()(vs)(bs)(Ln.Halves(two))(Ln.Start(l, two))(n)(top)(hp)(end)(start)(lim)(all)(used)(base)(many)(ground)(hole)(piece)(old)(short)(full)(0)(Ar.Addr(E.Areas(Ln.Halves(two)), Ln.Start(l, two), 1n, 47))(fi)(r)(ha)((reg(bs, two, l, v, 24, top, sm, vw, r0, {==}), (reg(bs, two, l, v, 16, hp, sm, vw, r1, {==}), (reg(bs, two, l, v, 18, end, sm, vw, r2, {==}), (reg(bs, two, l, v, G.Reg.start(), start, sm, vw, r3, {==}), (reg(bs, two, l, v, G.Reg.lim(), lim, sm, vw, r4, {==}), (reg(bs, two, l, v, G.Pages.all(), all, sm, vw, r5, {==}), (Ln.holds(bs, two, l, Ln.Halves(two), v, 80n, used, Ln.halves(two), sm, vw, k80, {==}), (Ln.holds(bs, two, l, Ln.Halves(two), v, 54n, base, Ln.halves(two), sm, vw, k54, {==}), (Ln.holds(bs, two, l, Ln.Halves(two), v, 55n, many, Ln.halves(two), sm, vw, k55, {==}), (Ln.holds(bs, two, l, Ln.Halves(two), v, 124n, ground, Ln.halves(two), sm, vw, k124, {==}), (Ln.holds(bs, two, l, Ln.Halves(two), v, 125n, hole, Ln.halves(two), sm, vw, k125, {==}), (Ln.holds(bs, two, l, Ln.Halves(two), v, 101n, old, Ln.halves(two), sm, vw, h101, {==}), (Ln.holds(bs, two, l, Ln.Halves(two), v, 89n, short, Ln.halves(two), sm, vw, k89, {==}), (Ln.holds(bs, two, l, Ln.Halves(two), v, 87n, full, Ln.halves(two), sm, vw, h87, {==}), Unit{})))))))))))))))(Ln.misses(E.Words(top, hp, end, start, lim, all, used, base, many, ground, hole, piece, old, short, full), 47, E.Areas(Ln.Halves(two)), Ln.Start(l, two), fi, {==}, {==}, {==})))), sm, fi, r, ha, vw, (r0, (r1, (r2, (r3, (r4, (r5, (k80, (k54, (k55, (k124, (k125, k89))))))))))), mi, open(E.After(top, hp, end, start, lim, all, used, base, many, ground, hole, piece, short, full), Me.Code.run(G.Group.slice(G.Early()), n, 0, 0, vs, bs), vs, E.Facts(Ln.Start(l, two), piece), bs, E.Areas(Ln.Halves(two)), Ln.Start(l, two), i, j,
        Ec.proven()(vs)(bs)(Ln.Halves(two))(Ln.Start(l, two))(n)(top)(hp)(end)(start)(lim)(all)(used)(base)(many)(ground)(hole)(piece)(old)(short)(full)(i)(j)(fi)(r)(ha)((reg(bs, two, l, v, 24, top, sm, vw, r0, {==}), (reg(bs, two, l, v, 16, hp, sm, vw, r1, {==}), (reg(bs, two, l, v, 18, end, sm, vw, r2, {==}), (reg(bs, two, l, v, G.Reg.start(), start, sm, vw, r3, {==}), (reg(bs, two, l, v, G.Reg.lim(), lim, sm, vw, r4, {==}), (reg(bs, two, l, v, G.Pages.all(), all, sm, vw, r5, {==}), (Ln.holds(bs, two, l, Ln.Halves(two), v, 80n, used, Ln.halves(two), sm, vw, k80, {==}), (Ln.holds(bs, two, l, Ln.Halves(two), v, 54n, base, Ln.halves(two), sm, vw, k54, {==}), (Ln.holds(bs, two, l, Ln.Halves(two), v, 55n, many, Ln.halves(two), sm, vw, k55, {==}), (Ln.holds(bs, two, l, Ln.Halves(two), v, 124n, ground, Ln.halves(two), sm, vw, k124, {==}), (Ln.holds(bs, two, l, Ln.Halves(two), v, 125n, hole, Ln.halves(two), sm, vw, k125, {==}), (Ln.holds(bs, two, l, Ln.Halves(two), v, 101n, old, Ln.halves(two), sm, vw, h101, {==}), (Ln.holds(bs, two, l, Ln.Halves(two), v, 89n, short, Ln.halves(two), sm, vw, k89, {==}), (Ln.holds(bs, two, l, Ln.Halves(two), v, 87n, full, Ln.halves(two), sm, vw, h87, {==}), Unit{})))))))))))))))(mi)))

def early() -> Early.law():
  +vs => +bs => +two => +l => +n => +v => +top => +hp => +end => +start => +lim => +all => +used => +base => +many => +ground => +hole => +piece => +short => +i => +j => +sm => +fi => +r => +ha => +vw => +kn => +mi => early.of(vs, bs, two, l, n, v, top, hp, end, start, lim, all, used, base, many, ground, hole, piece, short, i, j, sm, fi, r, ha, vw, kn, mi, Ln.there(bs, two, l, v, 101n, {==}, sm, vw), Ln.there(bs, two, l, v, 87n, {==}, sm, vw))
