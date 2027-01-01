# Leave, on what the lane sees
# ============================
#
# Leave of ../../Machine/group.bend from its first word to its last, as a run on the view v of the lane. Fit: what it asks. Done: the buffers cs before Show (./lanes_leaves_puts.bend), the end zs, ds of Show, and the end of all
# (Fin and Left of ./lanes_leaves_show.bend). LEMMA code: Fit gives Done.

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
import ../../Machine/proofs/still.bend as St
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/adopt_text.bend as X
import ../../Machine/proofs/leave_text.bend as Y
import ../../Machine/proofs/leave.bend as Le
import ../../Link/proofs/state.bend as Ls
import ./lanes_links.bend as Ln
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/passes_step.bend as Ps
import ../../Machine/proofs/slice_zero.bend as Z
import ./lanes_late_view.bend as Vw
import ./lanes_leave.bend as Lv
import ./lanes_leaves_puts.bend as Up
import ./lanes_leaves_show.bend as Lw

def Vals() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

# What Leave asks
# ---------------

def Words(+vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +b: Bool, +id: Nat, +a: Nat, +ba: Nat, +x: U32, +gl: U32, +gh: U32, +ph: U32, +fl: U32, +fh: U32, +e: U32, +ws: Lv.Ones()) -> Data:
  Gc.And(Gc.And({Y.Is.full(x, a) == False{} : Bool}, Gc.And(S.Link.is(v, two, G.At.epoch(), e), Lv.Registers(v, a, ba, x))),
    Gc.And(Gc.And(Lv.Entries.at(ws, v, two, 0n), Gc.And(S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(List.length(&2, Lv.One, ws)))), S.Bytes(id)), S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(List.length(&2, Lv.One, ws)))), ph))),
      Gc.And(Gc.And(Lv.Frames.at(ws, v, 1n+ba), Lv.Two.at(v, Nat.add(List.length(&2, Lv.One, ws), 1n+ba), fl, fh)), Gc.And(Lv.Readable(v, id, 6, 7, 8), Gc.And(Gc.And(Hp.Ex(U32, x => S.Note.is(v, a, 0, x)), Lv.Free.at(v, 1n+a)), Lv.Frees.at(ws, v, 2n+a))))))

def Knows(+vs: Vals(), +b: Bool, +gl: U32, +gh: U32, +ws: Lv.Ones()) -> Data:
  Gc.And(S.Vars.has(vs, G.Bank(), Me.Bit(b)), Gc.And(S.Vars.has(vs, G.GL(), gl), Gc.And(S.Vars.has(vs, G.GH(), gh), S.Vars.has(vs, G.Ent(), U32.inc(U32.from_nat(List.length(&2, X.Ent, Lv.Ents(ws))))))))

def Fit(+vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +b: Bool, +id: Nat, +a: Nat, +ba: Nat, +x: U32, +gl: U32, +gh: U32, +ph: U32, +fl: U32, +fh: U32, +e: U32, +ws: Lv.Ones()) -> Data:
  Gc.And(Gc.And(L.Yes(Nat.is_le(List.length(&2, Lv.One, ws), 7n)), Gc.And(Sw.Small(two), Ar.Areas.fine(Y.Areas(Ln.Halves(two), id, a, ba)))), Gc.And(Gc.And(Lw.Here(two, vs, v), {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}), Gc.And(Knows(vs, b, gl, gh, ws), Words(vs, v, two, b, id, a, ba, x, gl, gh, ph, fl, fh, e, ws))))

# The variables before Show
# -------------------------

def Named(+k: U32) -> Data:
  Gc.And({U32.is_eq(G.T(), k) == False{} : Bool}, {U32.is_eq(G.U0(), k) == False{} : Bool})

def reads.keep(es: X.Ents(), +i: U32, +us: V.Facts(), +rs: Ar.Areas(), +vs: Vals(), +k: U32, +x: U32, +n: {U32.is_eq(G.T(), k) == False{} : Bool}, h: S.Vars.has(L.Puts(V.Un(us, rs), vs), k, x)) -> S.Vars.has(L.Puts(V.Un(Y.Reads(es, i, us), rs), vs), k, x):
  match es:
    case Nil{}:
      h
    case Con{_, +rest}:
      reads.keep(rest, U32.inc(i), Con{V.Fact{G.T(), Ar.Wrd{4n, Y.At(i, 2)}}, us}, rs, vs, k, x, n,
        Ps.held.other(L.Puts(V.Un(us, rs), vs), G.T(), k, x, Ar.Real(Ar.Wrd{4n, Y.At(i, 2)}, rs), n, h))

# LEMMA: a variable that is not T and not U0 stays
def vars.keep(+vs: Vals(), +two: Nat, +id: Nat, +a: Nat, +ba: Nat, +ws: Lv.Ones(), +k: U32, +x: U32, +n: Named(k), h: S.Vars.has(vs, k, x)) -> S.Vars.has(Up.Vars(vs, two, id, a, ba, ws), k, x):
  (+n1, +n2) = n
  +rs = Y.Areas(Ln.Halves(two), id, a, ba)
  +u1 = {Ar.Real(Ar.Wrd{4n, Y.At(U32.from_nat(List.length(&2, X.Ent, Lv.Ents(ws))), 2)}, rs) : U32}
  reads.keep(Lv.Ents(ws), 0, [V.Fact{G.U0(), Ar.Ptr{3n, 0}}, V.Fact{G.U0(), Ar.Wrd{4n, Y.At(U32.from_nat(List.length(&2, X.Ent, Lv.Ents(ws))), 2)}}], rs, vs, k, x, n1,
    Ps.held.other(Me.With(U32, vs, G.U0(), 0, u1), G.U0(), k, x, Ar.Real(Ar.Ptr{3n, 0}, rs), n2, Ps.held.other(vs, G.U0(), k, x, u1, n2, h)))

def zero.keep(+vs: Vals(), +k: U32, +x: U32, +n: {U32.is_eq(G.Base(), k) == False{} : Bool}, h: S.Vars.has(vs, k, x)) -> S.Vars.has(Z.Z(vs), k, x):
  Ps.held.other(vs, G.Base(), k, x, 0, n, h)

def room(+vs: Vals(), +two: Nat, +id: Nat, +a: Nat, +ba: Nat, +ws: Lv.Ones(), h: L.Room(vs)) -> L.Room(Up.Vars(vs, two, id, a, ba, ws)):
  L.room.puts(V.Un(Y.Reads(Lv.Ents(ws), 0, [V.Fact{G.U0(), Ar.Ptr{3n, 0}}, V.Fact{G.U0(), Ar.Wrd{4n, Y.At(U32.from_nat(List.length(&2, X.Ent, Lv.Ents(ws))), 2)}}]), Y.Areas(Ln.Halves(two), id, a, ba)), vs, h)

def zero.room(+vs: Vals(), h: L.Room(vs)) -> L.Room(Z.Z(vs)):
  L.room.puts([L.Known{G.Base(), 0}], vs, h)

# The word that says how long the frames are
# ------------------------------------------

def far.at(q: Bool, +i: U32) -> {W.Apart(Bool.pick(U32, q, 0, 1), i, 3, 4) == True{} : Bool}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def far(ps: V.Cells(), +rs: Ar.Areas(), +s: U32) -> R.Miss(ps, rs, s, 3, 4):
  match ps:
    case Nil{}:
      Unit{}
    case Con{V.Cell{+r, +q, _}, rest}:
      (far.at(Ar.Area.c(Ar.Nth(rs, r)), Ar.Addr(rs, s, r, q)), far(rest, rs, s))

def far.words(+two: Nat, +id: Nat, +a: Nat, +ba: Nat, +ws: Lv.Ones()) -> Up.Missed(two, 0n, id, a, ba, ws, 3, 4):
  far(Y.Words(0, 0, Ar.Num{0}, 0, 0, Ar.Num{0}, Ar.Num{0}, Ar.Num{0}, Lv.Ents(ws), Lv.Ents(ws), Ar.Num{0}, Ar.Num{0}, Ar.Num{0}), Y.Areas(Ln.Halves(two), id, a, ba), Ln.Start(0n, two))

# Up to Show
# ----------

def rel.is(+two: Nat, +id: Nat, +a: Nat, +ba: Nat, +vs: Vals(), h: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two)))) -> S.Vars.has(vs, G.Rel(), Ar.Real(Ar.Wrd{1n, 0}, Y.Areas(Ln.Halves(two), id, a, ba))):
  %Equal.sym(Nat, Nat.double(Ln.Halves(two)), Sl.Slice.links(two), Ln.halves(two)) : S.Vars.has(vs, G.Rel(), U32.add(Gr.U(_), 0))
  %Equal.sym(U32, U32.add(Gr.U(Sl.Slice.links(two)), 0), Gr.U(Sl.Slice.links(two)), Gr.zero(Gr.U(Sl.Slice.links(two)))) : S.Vars.has(vs, G.Rel(), _)
  h

def ups.of(+vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +b: Bool, +id: Nat, +a: Nat, +ba: Nat, +x: U32, +gl: U32, +gh: U32, +ph: U32, +fl: U32, +fh: U32, +e: U32, +ws: Lv.Ones(), +hn: L.Yes(Nat.is_le(List.length(&2, Lv.One, ws), 7n)), +sm: Sw.Small(two), +fi: Ar.Areas.fine(Y.Areas(Ln.Halves(two), id, a, ba)), +r: L.Room(vs), +hr: Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +hv: S.View.of(v, 0n, two, v), +kn: Knows(vs, b, gl, gh, ws), +wd: Words(vs, v, two, b, id, a, ba, x, gl, gh, ph, fl, fh, e, ws), hb: Hp.Ex(U32, a0 => Z.Has(vs, a0))) -> Sigma<Mm.Buffers, cs => Up.Ups(Z.Z(vs), v, two, 0n, 0, b, id, a, ba, x, gl, gh, e, ws, cs)>:
  (+k1, (+k2, (+k3, +k4))) = kn
  ((+hq, (+ep, +mr)), ((+en, +lr), ((+fr, +lf), (+rc, (+pl, +pf))))) = wd
  (+a0, +h0) = hb
  Up.puts(ws, Z.Z(vs), v, two, 0n, 0, b, id, a, ba, x, gl, gh, ph, fl, fh, e, v, hn, sm, fi, zero.room(vs, r),
    (rel.is(two, id, a, ba, Z.Z(vs), zero.keep(vs, G.Rel(), Gr.U(Sl.Slice.links(two)), {==}, hr)), (Z.zero.is(vs, a0, h0), (zero.keep(vs, G.Bank(), Me.Bit(b), {==}, k1), (zero.keep(vs, G.GL(), gl, {==}, k2), (zero.keep(vs, G.GH(), gh, {==}, k3), (zero.keep(vs, G.Ent(), U32.inc(U32.from_nat(List.length(&2, X.Ent, Lv.Ents(ws)))), {==}, k4), Unit{})))))),
    hv, hq, ep, mr, en, lr, fr, lf, rc, pl, pf)

def ups(+vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +b: Bool, +id: Nat, +a: Nat, +ba: Nat, +x: U32, +gl: U32, +gh: U32, +ph: U32, +fl: U32, +fh: U32, +e: U32, +ws: Lv.Ones(), h: Fit(vs, v, two, b, id, a, ba, x, gl, gh, ph, fl, fh, e, ws), hb: Hp.Ex(U32, a0 => Z.Has(vs, a0))) -> Sigma<Mm.Buffers, cs => Up.Ups(Z.Z(vs), v, two, 0n, 0, b, id, a, ba, x, gl, gh, e, ws, cs)>:
  ((+hn, (+sm, +fi)), ((((_, +r), ((_, (+hr, _)), _)), +sz), (+kn, +wd))) = h
  ups.of(vs, v, two, b, id, a, ba, x, gl, gh, ph, fl, fh, e, ws, hn, sm, fi, r, hr, (Vw.words(Sl.Slice.size(two), v), (sz, ({==}, ({==}, {==})))), kn, wd, hb)

# The whole code
# --------------

# cs: before Show. zs, ds: behind it. xs: the variables at the end, with the start a0 of the slice
def Done(+vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +b: Bool, +id: Nat, +a: Nat, +ba: Nat, +x: U32, +gl: U32, +gh: U32, +ph: U32, +fl: U32, +fh: U32, +e: U32, +ws: Lv.Ones(), +pc: U32, +a0: U32, +cs: Mm.Buffers, +zs: Vals(), +ds: Mm.Buffers, +xs: Vals()) -> Type:
  {Me.Code.run(G.Leave(), 0, 0, 0, vs, v) == Some{Me.St{xs, Lw.Left(two, ds)}} : End()} & Gc.And({Lw.Fin(pc, zs) == Z.Z(xs) : Vals()}, Z.Has(xs, a0)) & {Me.Code.run(G.Show(), 0, 0, 0, Up.Vars(Z.Z(vs), two, id, a, ba, ws), cs) == Some{Me.St{zs, ds}} : End()} & Gc.And(Lw.Here(two, Up.Vars(Z.Z(vs), two, id, a, ba, ws), cs), Lw.Here(two, zs, ds)) &
    Lv.Leaves(cs, two, 0n, b, id, a, x, gl, gh, e, ws) & {W.Size(cs, 0) == W.Size(v, 0) : Maybe<&2, U32>} & (@+c: U32 -> @+j: U32 -> Up.Missed(two, 0n, id, a, ba, ws, c, j) -> C.Kept(v, cs, c, j))

# the slice at 0 is the code
def rest.zero.of(+p: Vals(), +cs: Mm.Buffers, +xs: Vals(), +u: Mm.Buffers, +hz: Z.Has(p, 0), r: Z.Rel(Me.Code.run(G.Group.slice(Y.Rest()), 0, 0, 0, Z.Z(p), cs), Some{Me.St{xs, u}}, 0)) -> {T.Code(Y.Rest(), 0, p, cs) == Some{Me.St{xs, u}} : End()}:
  (+f, +hx) = r
  %L.with.self(p, G.Base(), 0, 0, hz) : {Me.Code.run(G.Group.slice(Y.Rest()), 0, 0, 0, _, cs) == Some{Me.St{xs, u}} : End()}
  %L.with.self(xs, G.Base(), 0, 0, hx) : {Me.Code.run(G.Group.slice(Y.Rest()), 0, 0, 0, Z.Z(p), cs) == Some{Me.St{_, u}} : End()}
  f

def rest.zero(+p: Vals(), +cs: Mm.Buffers, +xs: Vals(), +u: Mm.Buffers, +hz: Z.Has(p, 0), +e: {Me.Code.run(Y.Rest(), 0, 0, 0, p, cs) == Some{Me.St{xs, u}} : End()}, r: Z.Rel(Me.Code.run(G.Group.slice(Y.Rest()), 0, 0, 0, Z.Z(p), cs), Me.Code.run(Y.Rest(), 0, 0, 0, p, cs), 0)) -> {T.Code(Y.Rest(), 0, p, cs) == Some{Me.St{xs, u}} : End()}:
  rest.zero.of(p, cs, xs, u, hz, (%e : Z.Rel(Me.Code.run(G.Group.slice(Y.Rest()), 0, 0, 0, Z.Z(p), cs), _, 0); r))

def done.at(+vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +b: Bool, +id: Nat, +a: Nat, +ba: Nat, +x: U32, +gl: U32, +gh: U32, +ph: U32, +fl: U32, +fh: U32, +e: U32, +ws: Lv.Ones(), +pc: U32, +a0: U32, +cs: Mm.Buffers, +zs: Vals(), +ds: Mm.Buffers, +es: {Me.Code.run(G.Show(), 0, 0, 0, Up.Vars(Z.Z(vs), two, id, a, ba, ws), cs) == Some{Me.St{zs, ds}} : End()}, +h1: Lw.Here(two, Up.Vars(Z.Z(vs), two, id, a, ba, ws), cs), +h2: Lw.Here(two, zs, ds), +lf: Lv.Leaves(cs, two, 0n, b, id, a, x, gl, gh, e, ws), +sz: {W.Size(cs, 0) == W.Size(v, 0) : Maybe<&2, U32>}, k: @+c: U32 -> @+j: U32 -> Up.Missed(two, 0n, id, a, ba, ws, c, j) -> C.Kept(v, cs, c, j), s: Z.Same(G.Leave(), 0, vs, v, a0, Lw.Fin(pc, zs), Lw.Left(two, ds))) ->
  Sigma<Mm.Buffers, cs => Sigma<Vals(), zs => Sigma<Mm.Buffers, ds => Sigma<Vals(), xs => Done(vs, v, two, b, id, a, ba, x, gl, gh, ph, fl, fh, e, ws, pc, a0, cs, zs, ds, xs)>>>>:
  (+xs, (+r, +m)) = s
  (cs, (zs, (ds, (xs, (r, (m, (es, ((h1, h2), (lf, (sz, k))))))))))

def done.show(+vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +b: Bool, +id: Nat, +a: Nat, +ba: Nat, +x: U32, +gl: U32, +gh: U32, +ph: U32, +fl: U32, +fh: U32, +e: U32, +ws: Lv.Ones(), +pc: U32, +a0: U32, +h0: Z.Has(vs, a0), +cs: Mm.Buffers, +e1: {Me.Code.run(G.Group.slice(G.Leave()), 0, 0, 0, Z.Z(vs), v) == T.Code(Y.Rest(), 0, Up.Vars(Z.Z(vs), two, id, a, ba, ws), cs) : End()}, +h1: Lw.Here(two, Up.Vars(Z.Z(vs), two, id, a, ba, ws), cs), +lf: Lv.Leaves(cs, two, 0n, b, id, a, x, gl, gh, e, ws), +sz: {W.Size(cs, 0) == W.Size(v, 0) : Maybe<&2, U32>}, k: @+c: U32 -> @+j: U32 -> Up.Missed(two, 0n, id, a, ba, ws, c, j) -> C.Kept(v, cs, c, j), +hz: Z.Has(Up.Vars(Z.Z(vs), two, id, a, ba, ws), 0), s: Sigma<&2, &2, Vals(), zs => Sigma<&2, &2, Mm.Buffers, ds => K.P2(K.P2({Me.Code.run(G.Show(), 0, 0, 0, Up.Vars(Z.Z(vs), two, id, a, ba, ws), cs) == Some{Me.St{zs, ds}} : End()}, Lw.Here(two, zs, ds)), Lw.Gone(0, two, Y.Rest(), Up.Vars(Z.Z(vs), two, id, a, ba, ws), cs, zs, ds, pc))>>) ->
  Sigma<Mm.Buffers, cs => Sigma<Vals(), zs => Sigma<Mm.Buffers, ds => Sigma<Vals(), xs => Done(vs, v, two, b, id, a, ba, x, gl, gh, ph, fl, fh, e, ws, pc, a0, cs, zs, ds, xs)>>>>:
  (+zs, (+ds, ((+es, +h2), (+er, _)))) = s
  done.at(vs, v, two, b, id, a, ba, x, gl, gh, ph, fl, fh, e, ws, pc, a0, cs, zs, ds, es, h1, h2, lf, sz, k, Z.same(G.Leave(), 0, 0, vs, v, a0, Lw.Fin(pc, zs), Lw.Left(two, ds), h0, {==},
    Equal.trans(End(), Me.Code.run(G.Group.slice(G.Leave()), 0, 0, 0, Z.Z(vs), v), T.Code(Y.Rest(), 0, Up.Vars(Z.Z(vs), two, id, a, ba, ws), cs), Some{Me.St{Lw.Fin(pc, zs), Lw.Left(two, ds)}}, e1, rest.zero(Up.Vars(Z.Z(vs), two, id, a, ba, ws), cs, Lw.Fin(pc, zs), Lw.Left(two, ds), hz, er, Z.code(Y.Rest(), 0, 0, 0, 0, Up.Vars(Z.Z(vs), two, id, a, ba, ws), cs, 0, hz, {==})))))

def table.of(+bs: Mm.Buffers, +cs: Mm.Buffers, +y: U32, +h: {Me.Read(bs, 3, 4) == Some{y} : Maybe<&2, U32>}, k: C.Kept(bs, cs, 3, 4)) -> {Me.Read(cs, 3, 4) == Some{y} : Maybe<&2, U32>}:
  (+e, _) = k
  Equal.trans(Maybe<&2, U32>, Me.Read(cs, 3, 4), Me.Read(bs, 3, 4), Some{y}, e, h)

# the same end again, for one word
def word.of(+vs: Vals(), +v: Mm.Buffers, +two: Nat, +b: Bool, +id: Nat, +a: Nat, +ba: Nat, +x: U32, +gl: U32, +gh: U32, +e: U32, +ws: Lv.Ones(), +ds: Mm.Buffers, +r: {Me.Code.run(G.Group.slice(Le.Puts()), 0, 0, 0, Z.Z(vs), v) == Some{Me.St{Up.Vars(Z.Z(vs), two, id, a, ba, ws), ds}} : End()}, +c: U32, +j: U32, +mi: Up.Missed(two, 0n, id, a, ba, ws, c, j), q: Sigma<Mm.Buffers, cs => Up.Ups(Z.Z(vs), v, two, 0n, 0, b, id, a, ba, x, gl, gh, e, ws, cs)>) -> C.Kept(v, ds, c, j):
  (+cs, (+r2, (_, (_, (_, k))))) = q
  %Up.ends.same(Me.Code.run(G.Group.slice(Le.Puts()), 0, 0, 0, Z.Z(vs), v), Up.Vars(Z.Z(vs), two, id, a, ba, ws), ds, cs, r, r2) : C.Kept(v, _, c, j)
  k(c)(j)(mi)

def here.before(+vs: Vals(), +v: Mm.Buffers, +two: Nat, +id: Nat, +a: Nat, +ba: Nat, +ws: Lv.Ones(), +cs: Mm.Buffers, h: Lw.Here(two, vs, v), +sz: {W.Size(cs, 0) == W.Size(v, 0) : Maybe<&2, U32>}, +t: C.Kept(v, cs, 3, 4)) -> Lw.Here(two, Up.Vars(Z.Z(vs), two, id, a, ba, ws), cs):
  ((+l, +r), ((_, (+hr, _)), ((+n, (+f, +q)), +t4))) = h
  ((l, room(Z.Z(vs), two, id, a, ba, ws, zero.room(vs, r))), ((Unit{}, (vars.keep(Z.Z(vs), two, id, a, ba, ws, G.Rel(), Gr.U(Sl.Slice.links(two)), ({==}, {==}), zero.keep(vs, G.Rel(), Gr.U(Sl.Slice.links(two)), {==}, hr)), Unit{})),
    ((n, (Equal.trans(Maybe<&2, U32>, W.Size(cs, 0), W.Size(v, 0), Some{n}, sz, f), q)), table.of(v, cs, Gr.U(two), t4, t))))

def fit.here(+vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +b: Bool, +id: Nat, +a: Nat, +ba: Nat, +x: U32, +gl: U32, +gh: U32, +ph: U32, +fl: U32, +fh: U32, +e: U32, +ws: Lv.Ones(), h: Fit(vs, v, two, b, id, a, ba, x, gl, gh, ph, fl, fh, e, ws)) -> Lw.Here(two, vs, v):
  (_, ((hh, _), _)) = h
  hh

def done.ups(+vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +b: Bool, +id: Nat, +a: Nat, +ba: Nat, +x: U32, +gl: U32, +gh: U32, +ph: U32, +fl: U32, +fh: U32, +e: U32, +ws: Lv.Ones(), +pc: U32, +a0: U32, +h: Fit(vs, v, two, b, id, a, ba, x, gl, gh, ph, fl, fh, e, ws), +hp: S.Vars.has(vs, Ma.Pc(), pc), +h0: Z.Has(vs, a0), q: Sigma<Mm.Buffers, cs => Up.Ups(Z.Z(vs), v, two, 0n, 0, b, id, a, ba, x, gl, gh, e, ws, cs)>) ->
  Sigma<Mm.Buffers, cs => Sigma<Vals(), zs => Sigma<Mm.Buffers, ds => Sigma<Vals(), xs => Done(vs, v, two, b, id, a, ba, x, gl, gh, ph, fl, fh, e, ws, pc, a0, cs, zs, ds, xs)>>>>:
  (+cs, (+r1, (+e1, (+lf, (+sz, k))))) = q
  +h1 = {here.before(vs, v, two, id, a, ba, ws, cs, fit.here(vs, v, two, b, id, a, ba, x, gl, gh, ph, fl, fh, e, ws, h), sz, word.of(vs, v, two, b, id, a, ba, x, gl, gh, e, ws, cs, r1, 3, 4, far.words(two, id, a, ba, ws), ups(vs, v, two, b, id, a, ba, x, gl, gh, ph, fl, fh, e, ws, h, (a0, h0)))) : Lw.Here(two, Up.Vars(Z.Z(vs), two, id, a, ba, ws), cs)}
  done.show(vs, v, two, b, id, a, ba, x, gl, gh, ph, fl, fh, e, ws, pc, a0, h0, cs, e1, h1, lf, sz, k, vars.keep(Z.Z(vs), two, id, a, ba, ws, G.Base(), 0, ({==}, {==}), Z.zero.is(vs, a0, h0)),
    Lw.goes(0, two, Up.Vars(Z.Z(vs), two, id, a, ba, ws), cs, pc, vars.keep(Z.Z(vs), two, id, a, ba, ws, Ma.Pc(), pc, ({==}, {==}), zero.keep(vs, Ma.Pc(), pc, {==}, hp)), h1))

# LEMMA. a0: where the slice of the lane starts
def code(+vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +b: Bool, +id: Nat, +a: Nat, +ba: Nat, +x: U32, +gl: U32, +gh: U32, +ph: U32, +fl: U32, +fh: U32, +e: U32, +ws: Lv.Ones(), +pc: U32, +a0: U32, +h: Fit(vs, v, two, b, id, a, ba, x, gl, gh, ph, fl, fh, e, ws), +hp: S.Vars.has(vs, Ma.Pc(), pc), +h0: Z.Has(vs, a0)) ->
  Sigma<Mm.Buffers, cs => Sigma<Vals(), zs => Sigma<Mm.Buffers, ds => Sigma<Vals(), xs => Done(vs, v, two, b, id, a, ba, x, gl, gh, ph, fl, fh, e, ws, pc, a0, cs, zs, ds, xs)>>>>:
  done.ups(vs, v, two, b, id, a, ba, x, gl, gh, ph, fl, fh, e, ws, pc, a0, h, hp, h0, ups(vs, v, two, b, id, a, ba, x, gl, gh, ph, fl, fh, e, ws, h, (a0, h0)))
