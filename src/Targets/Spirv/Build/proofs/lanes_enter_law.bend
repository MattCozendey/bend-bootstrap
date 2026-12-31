# A lane takes an offer
# =====================
#
# The proof of Enter of ./lanes_enter.bend, from the runs of lanes_enter_run.bend, the places of lanes_enter_places.bend and the memory of lanes_watch.bend.
# The base of the lane is the word 960 + b, as in lanes_note_law.bend.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Code/impl.bend as Cd
import ../../Link/proofs/exp.bend as Ex
import ../../Link/proofs/refs.bend as Rf
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Machine/group.bend as G
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../tuning.bend as Tune
import ./lanes_apart.bend as A
import ./lanes_frame.bend as Fr
import ./lanes_holds.bend as H
import ./lanes_jumps.bend as J
import ./lanes_note_run.bend as Nr
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_watch.bend as Wa
import ./lanes_words.bend as Lw
import Base
import ../../Machine/impl.bend as Ma
import ../../Link/proofs/frames.bend as Fr0
import ../../../../Compiler/Native/calls.bend as Nc
import ./lanes_place.bend as Lp
import ./lanes_note_law.bend as Nl
import ./lanes_enter.bend as E
import ./lanes_enter_run.bend as Er
import ./lanes_enter_control.bend as Cc
import ./lanes_enter_places.bend as Ep

# The head: the record is read, and the lane says whose work it does
# ------------------------------------------------------------------

def Kn(+rl: U32, +t: U32) -> Le.Sets():
  [Le.Known{G.T(), t}, Le.Known{G.Rel(), rl}]

def head.go(+vs: List<&2, U32>, +v: Mm.Buffers, +rl: U32, +t: U32, +j: U32, +l: U32, +h: U32, +e: R.End(), +r: Le.Room(vs), +hj: {Me.Bin.eval(Sh.Bin.shr{}, t, 2) == Some{j} : Maybe<&2, U32>}, hl: {Me.Read(v, 1, U32.add(j, 0)) == Some{l} : Maybe<&2, U32>}, hh: {Me.Read(v, 1, U32.add(j, 1)) == Some{h} : Maybe<&2, U32>}, i: W.In(v, 0, U32.add(rl, G.At.own())),
  next: T.Go(G.Seq(E.Begin(), E.Rest()), Con{Le.Known{G.GH(), h}, Con{Le.Known{G.GL(), l}, Kn(rl, t)}}, vs, [St.Store{0, U32.add(rl, G.At.own()), t}], v, e)) -> T.Go(G.Enter(), Kn(rl, t), vs, Nil{}, v, e):
  +u0 = {Kn(rl, t) : Le.Sets()}
  +u1 = {Con{Le.Known{G.GL(), l}, u0} : Le.Sets()}
  +u2 = {Con{Le.Known{G.GH(), h}, u1} : Le.Sets()}
  +d2 = {G.Seq(E.Begin(), E.Rest()) : Sh.Code}
  +d1 = {G.Hold(G.K(G.At.own()), G.V(G.T()), d2) : Sh.Code}
  T.go.set(G.GL(), G.Rec(G.V(G.T()), G.K(0)), Ma.Let(G.GH(), G.Rec(G.V(G.T()), G.K(1)), d1), u0, vs, Nil{}, v, l, e, r, {==}, Unit{},
    T.ev.at(1, Ma.Add(Ma.Shr(G.V(G.T()), 2), G.K(0)), u0, vs, Nil{}, v, U32.add(j, 0), l, T.ev.op(Sh.Bin.add{}, Ma.Shr(G.V(G.T()), 2), G.K(0), u0, vs, Nil{}, v, j, 0, U32.add(j, 0), T.ev.op(Sh.Bin.shr{}, G.V(G.T()), G.K(2), u0, vs, Nil{}, v, t, 2, j, {==}, {==}, hj), {==}, {==}), hl),
  T.go.set(G.GH(), G.Rec(G.V(G.T()), G.K(1)), d1, u1, vs, Nil{}, v, h, e, r, {==}, Unit{},
    T.ev.at(1, Ma.Add(Ma.Shr(G.V(G.T()), 2), G.K(1)), u1, vs, Nil{}, v, U32.add(j, 1), h, T.ev.op(Sh.Bin.add{}, Ma.Shr(G.V(G.T()), 2), G.K(1), u1, vs, Nil{}, v, j, 1, U32.add(j, 1), T.ev.op(Sh.Bin.shr{}, G.V(G.T()), G.K(2), u1, vs, Nil{}, v, t, 2, j, {==}, {==}, hj), {==}, {==}), hh),
  T.go.put(0, Ma.Add(G.V(G.Rel()), G.K(G.At.own())), G.V(G.T()), d2, u2, vs, Nil{}, v, U32.add(rl, G.At.own()), t, e, r, {==}, Unit{}, {==}, {==}, i, next)))

def head(+vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +id: Nat, +l: U32, +h: U32, +e: R.End(), +r: Le.Room(vs), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ht: S.Vars.has(vs, G.T(), S.Bytes(id)), +hj: {Me.Bin.eval(Sh.Bin.shr{}, S.Bytes(id), 2) == Some{Ls.At(id)} : Maybe<&2, U32>}, hl: S.Note.is(v, id, 0, l), hh: S.Note.is(v, id, 1, h),
  i: W.In(v, 0, J.Link.word(two, G.At.own())), next: {Me.Code.run(G.Seq(E.Begin(), E.Rest()), 0, 0, 0, E.Named.vars(vs, l, h), E.Named(v, two, id)) == e : R.End()}) -> {Me.Code.run(G.Enter(), 0, 0, 0, vs, v) == e : R.End()}:
  +kn = {Kn(Gr.U(Sl.Slice.links(two)), S.Bytes(id)) : Le.Sets()}
  +q = {Le.selfs(kn, vs, (ht, (hr, Unit{}))) : {Le.Puts(kn, vs) == vs : List<&2, U32>}}
  %q : {Me.Code.run(G.Enter(), 0, 0, 0, _, v) == e : R.End()}
  head.go(vs, v, Gr.U(Sl.Slice.links(two)), S.Bytes(id), Ls.At(id), l, h, e, r, hj, hl, hh, i,
    (%Equal.sym(List<&2, U32>, Le.Puts(kn, vs), vs, q) : {Me.Code.run(G.Seq(E.Begin(), E.Rest()), 0, 0, 0, E.Named.vars(_, l, h), E.Named(v, two, id)) == e : R.End()}; next))

# The buffers after each part of the rest
# ---------------------------------------

def P(+b: Nat) -> U32:
  Ls.At(Nl.Spot(b, 0n))

def Cs.a(+two: Nat, +id: Nat) -> St.Stores():
  Er.Cs.a(Gr.U(Sl.Slice.links(two)), S.Bytes(id))

def Cs.c(+top: Nat, +l: U32, +h: U32) -> St.Stores():
  Er.Cs.c(Ls.At(Ep.Fp(top)), l, h)

def V1(+u1: Mm.Buffers, +two: Nat, +id: Nat) -> Mm.Buffers:
  St.After(Cs.a(two, id), u1)

def V2(+u1: Mm.Buffers, +two: Nat, +id: Nat, +b: Nat, +l: U32, +h: U32) -> Mm.Buffers:
  St.After(Nr.Cs2(l, h, P(b)), V1(u1, two, id))

def V3(+u1: Mm.Buffers, +two: Nat, +top: Nat, +id: Nat, +b: Nat, +l: U32, +h: U32) -> Mm.Buffers:
  St.After(Cs.c(top, l, h), V2(u1, two, id, b, l, h))

# the variables that the rest sets
def X(+top: Nat, +b: Nat, +at: U32) -> Le.Sets():
  [Le.Known{Ma.Acc(), 4294967295}, Le.Known{Ma.Pc(), U32.add(at, 1)}, Le.Known{G.T2(), Ls.At(Ep.Fp(top))}, Le.Known{Ma.Alt(), Gr.U(Fr0.Alt(1n, top, False{}))}, Le.Known{Ma.Fp(), Gr.U(Ep.Fp(top))}, Le.Known{G.Join(), 1}, Le.Known{Ma.Sp(), 1},
    Le.Known{G.U0(), P(b)}, Le.Known{G.Ready(), 0}, Le.Known{G.Ripe(), 1}, Le.Known{G.Fc(), 1}, Le.Known{G.Ent(), 1}]

def size.after(+cs: St.Stores(), +v: Mm.Buffers, +a: Nat, t: St.There(cs, v), h: Cc.Size(v, a)) -> Cc.Size(St.After(cs, v), a):
  (f, e) = h
  (f, Equal.trans(Maybe<&2, U32>, W.Size(St.After(cs, v), 0), W.Size(v, 0), Some{Gr.U(Nat.add(128n, a))}, St.after.size(cs, v, 0, t), e))

def there.a(+u1: Mm.Buffers, +two: Nat, +id: Nat, +h: Cc.Size(u1, Sl.Slice.links(two))) -> St.There(Cs.a(two, id), u1):
  +a = Sl.Slice.links(two)
  (Ep.link.in(u1, a, 65n, {==}, h), (Ep.link.in(u1, a, 64n, {==}, h), (Ep.link.in(u1, a, 17n, {==}, h), Unit{})))

def there.b(+v: Mm.Buffers, +b: Nat, +q: Nat, +l: U32, +h: U32, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q)) -> St.There(Nr.Cs2(l, h, P(b)), v):
  +one = Rf.buf.in.slot(v, 1, q, Nl.Spot(b, 0n), pg, fq, Nl.long.spot(b, 0n, q, {==}, le))
  (K.p2.snd(W.In(v, 1, P(b)), W.In(v, 1, U32.add(P(b), 1)), one), (K.p2.fst(W.In(v, 1, P(b)), W.In(v, 1, U32.add(P(b), 1)), one), Unit{}))

def there.c(+v: Mm.Buffers, +two: Nat, +top: Nat, +l: U32, +h: U32, +fi: Ep.Fine(Sl.Slice.links(two), Ep.Fp(top)), +s: Cc.Size(v, Sl.Slice.links(two))) -> St.There(Cs.c(top, l, h), v):
  (+le, _) = fi
  +a = Sl.Slice.links(two)
  +f = Ep.Fp(top)
  (Ep.local.in(v, a, f, 3n, {==}, le, s), (Ep.local.in(v, a, f, 2n, {==}, le, s), (Ep.local.in(v, a, f, 1n, {==}, le, s), (Ep.start(x => W.In(v, 0, x), Ls.At(f), Ep.local.in(v, a, f, 0n, {==}, le, s)), Unit{}))))

# LEMMA: the run of the rest
def rest(+ws1: List<&2, U32>, +u1: Mm.Buffers, +two: Nat, +top: Nat, +id: Nat, +b: Nat, +l: U32, +h: U32, +at: U32, +rg: U32, +r: Le.Room(ws1), +hr: S.Vars.has(ws1, G.Rel(), Gr.U(Sl.Slice.links(two))), +ht: S.Vars.has(ws1, Ma.Two(), Gr.U(two)), +hl: S.Vars.has(ws1, G.GL(), l), +hh: S.Vars.has(ws1, G.GH(), h),
  +e2: {two == Nat.double(top) : Nat}, +ft: Cc.Fits(Nat.double(top)), +own: S.Link.is(u1, two, G.At.own(), S.Bytes(id)), hg: {Me.Read(V1(u1, two, id), 0, G.Reg.base()) == Some{rg} : Maybe<&2, U32>}, hb: Nr.Reg.shr(rg, Ls.At(Nat.add(960n, b))), hp: {Me.Read(V2(u1, two, id, b, l, h), 1, U32.shrn(l, 2n)) == Some{at} : Maybe<&2, U32>},
  ta: St.There(Cs.a(two, id), u1), tb: St.There(Nr.Cs2(l, h, P(b)), V1(u1, two, id)), tc: St.There(Cs.c(top, l, h), V2(u1, two, id, b, l, h))) -> J.Runs(E.Rest(), ws1, u1, Le.Puts(X(top, b, at), ws1), V3(u1, two, top, id, b, l, h)):
  (+i65, (+i64, (+i17, _))) = ta
  (+j2, (+j1, _)) = tb
  (+k3, (+k2, (+k1, (+k0, _)))) = tc
  +rl = Gr.U(Sl.Slice.links(two))
  +tw = Gr.U(two)
  +fp = Gr.U(Ep.Fp(top))
  +al = Gr.U(Fr0.Alt(1n, top, False{}))
  +t = Ls.At(Ep.Fp(top))
  +v2 = V2(u1, two, id, b, l, h)
  +e = {Er.End.c(ws1, v2, rl, tw, l, h, P(b), fp, al, t, at) : R.End()}
  %Le.selfs(Er.Us(rl, tw, l, h), ws1, (hr, (ht, (hl, (hh, Unit{}))))) : {Me.Code.run(E.Rest(), 0, 0, 0, _, u1) == Some{Me.St{Le.Puts(X(top, b, at), _), V3(u1, two, top, id, b, l, h)}} : R.End()}
  Er.control(ws1, u1, rl, tw, l, h, S.Bytes(id), e, r, own, i17, i64, i65,
    Er.frame(ws1, V1(u1, two, id), rl, tw, l, h, P(b), rg, Ls.At(Nat.add(960n, b)), e, r, hg, hb, Nl.root(b, 0n), j1, j2,
      Er.locals(ws1, v2, rl, tw, l, h, P(b), fp, al, t, at, Gr.U(top), r, (%Equal.sym(Nat, two, Nat.double(top), e2) : {U32.add(64, U32.mul(1, Gr.U(_))) == fp : U32}; Ep.deep(top)), (%Equal.sym(Nat, two, Nat.double(top), e2) : {Me.Bin.eval(Sh.Bin.shr{}, Gr.U(_), 1) == Some{Gr.U(top)} : Maybe<&2, U32>}; Ep.half(top, ft)),
        Ep.other(top), Ep.twice(Ep.Fp(top)), hp, k0, k1, k2, k3)))

# The memory with the watched frame
# ---------------------------------

def Mem(+m: H.Mem(), +b: Nat, +w: Nt.Wd) -> H.Mem():
  Nt.Wds.set(m, Nl.Spot(b, 0n), w)

def Put(+b: Nat, +w: Nt.Wd) -> List<&2, S.Put>:
  [S.Put{Nl.Spot(b, 0n), w}]

def Space(+start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs) -> S.Space:
  S.Space{start, lim, Nat.add(960n, b), old, r, S.Lay{Nil{}, Nil{}}}

def grows(+m: H.Mem(), +b: Nat, +w: Nt.Wd, +hb: Gc.Le(64n, b)) -> Ah.Grows(m, Mem(m, b, w)):
  +two = {K.le.trans(2n, 64n, b, {==}, hb) : Gc.Le(2n, b)}
  Inl{Wa.get.other(Put(b, w), m, Nt.Flat.at(), (Wa.ne.above(Nt.Flat.at(), Nl.Spot(b, 0n), Li.le([b], [Li.Two{Li.E.k{2n}, Li.E.v{0n}}], Li.E.k{2n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}, (two, Unit{}), {==})), Unit{}))}

def area(+start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +w: Nt.Wd) -> S.Puts.in(Put(b, w), Wa.Area(Space(start, lim, b, old, r))):
  +ar = {Wa.Area(Space(start, lim, b, old, r)) : H.Spots()}
  (Wa.fst(S.In(ar, Nl.Spot(b, 0n), 1n), S.Puts.in([S.Put{b, Nt.Wd.raw{Nil{}}}], ar), Nl.in.area(start, lim, b, old, r, S.Lay{Nil{}, Nil{}}, 0n, w, {==})), Unit{})

def keeps(+m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +lane: Nat, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +w: Nt.Wd, +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, Space(start, lim, b, old, r))) ->
  H.Keeps(m, S.Lay{Nil{}, Nil{}}, shown, Mem(m, b, w), S.Lay{Nil{}, Nil{}}, shown):
  Wa.keeps(Tune.layout(), m, shown, notes, ss, lane, Space(start, lim, b, old, r), of, fine, Put(b, w), area(start, lim, b, old, r, w))

def wrote(+m: H.Mem(), +b: Nat, +w: Nt.Wd) -> S.Wrote(m, Mem(m, b, w), [Gc.Spot{Nl.Spot(b, 0n), 1n}]):
  (Put(b, w), ({==}, (Inl{(K.le.refl(Nl.Spot(b, 0n)), K.le.refl(1n+Nl.Spot(b, 0n)))}, Unit{})))

def words(+m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +b: Nat, +q: Nat, +l: U32, +h: U32, +w: Nt.Wd, +le: Nl.Long(b, q), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +hw: Lw.Is(n, ms, w, l, h), +x: Lw.Words(m, n, ms, v, 1, 0n), +t2: St.There(Nr.Cs2(l, h, P(b)), v)) ->
  Lw.Words(Mem(m, b, w), n, ms, St.After(Nr.Cs2(l, h, P(b)), v), 1, 0n):
  +p = P(b)
  +k = Nl.Spot(b, 0n)
  +c2 = {Nr.Cs2(l, h, p) : St.Stores()}
  +u = St.After(c2, v)
  +long = {Nl.long.spot(b, 0n, q, {==}, le) : Gc.Le(1n+k, Nl.P(q))}
  +n2 = Q.eq.sym(p, U32.add(p, 1), False{}, Ls.at.ne.next(k, Wa.fits31(k, q, fq, Wa.before(k, Nl.P(q), long))))
  Wa.put(m, k, n, ms, c2, v, q, w, t2, fq, pg, (({==}, Inr{{==}}), (({==}, Inl{{==}}), Unit{})), long,
    (l, (h, (hw, (Equal.trans(Maybe<&2, U32>, Me.Read(u, 1, p), St.Get(c2, v, 1, p), Some{l}, St.get(c2, v, 1, p, t2), Nl.first(l, h, p, v, n2)), Equal.trans(Maybe<&2, U32>, Me.Read(u, 1, U32.add(p, 1)), St.Get(c2, v, 1, U32.add(p, 1)), Some{h}, St.get(c2, v, 1, U32.add(p, 1), t2), Nl.second(l, h, p, v)))))), x)

# The frame is still held
# -----------------------

def Shows(+m: H.Mem(), +shown: H.Spots(), +g: Nt.Fn, +hs: Fl.Val, +fs: S.Frames(), +w: Nt.Wd) -> Data:
  S.Holds(m, S.Lay{Nil{}, Nil{}}, shown, Re.Frames.tree(Con{Fl.Frame{g, hs}, fs}), w)

def shows(+m: H.Mem(), +shown: H.Spots(), +b: Nat, +w: Nt.Wd, +g: Nt.Fn, +hs: Fl.Val, +fs: S.Frames(), k: H.Keeps(m, S.Lay{Nil{}, Nil{}}, shown, Mem(m, b, w), S.Lay{Nil{}, Nil{}}, shown), gr: Ah.Grows(m, Mem(m, b, w)), h: Shows(m, shown, g, hs, fs, w)) -> Shows(Mem(m, b, w), shown, g, hs, fs, w):
  H.keep(m, S.Lay{Nil{}, Nil{}}, shown, Mem(m, b, w), S.Lay{Nil{}, Nil{}}, shown, Re.Frames.tree(Con{Fl.Frame{g, hs}, fs}), w, k, gr, h)

def seen(+m: H.Mem(), +shown: H.Spots(), +b: Nat, +w: Nt.Wd, +g: Nt.Fn, +hs: Fl.Val, +fs: S.Frames(), h: Shows(Mem(m, b, w), shown, g, hs, fs, w)) -> Shows(Mem(m, b, w), shown, g, hs, fs, Nt.Mem.get(Mem(m, b, w), Nl.Spot(b, 0n))):
  %Equal.sym(Nt.Wd, Nt.Mem.get(Mem(m, b, w), Nl.Spot(b, 0n)), w, M.get.same(m, Nl.Spot(b, 0n), w)) : Shows(Mem(m, b, w), shown, g, hs, fs, _)
  h

# What is in control at the end
# -----------------------------

def Stay(+u1: Mm.Buffers, +two: Nat, +top: Nat, +id: Nat, +b: Nat, +l: U32, +h: U32) -> Data:
  Gc.And(St.There(Cs.a(two, id), u1), Gc.And(St.There(Nr.Cs2(l, h, P(b)), V1(u1, two, id)), Gc.And(St.There(Cs.c(top, l, h), V2(u1, two, id, b, l, h)), Ep.Fine(Sl.Slice.links(two), Ep.Fp(top)))))

# a link that is there after the first part
def link(+u1: Mm.Buffers, +two: Nat, +top: Nat, +id: Nat, +b: Nat, +l: U32, +h: U32, +j: Nat, +hj: Gc.Le(1n+j, 128n), +x: U32, g: Stay(u1, two, top, id, b, l, h), e: {Me.Read(V1(u1, two, id), 0, U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(j))) == Some{x} : Maybe<&2, U32>}) ->
  {Me.Read(V3(u1, two, top, id, b, l, h), 0, U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(j))) == Some{x} : Maybe<&2, U32>}:
  (_, (+tb, (+tc, +fi))) = g
  +a = Sl.Slice.links(two)
  +v1 = V1(u1, two, id)
  +v2 = V2(u1, two, id, b, l, h)
  +i = U32.add(Gr.U(a), Gr.U(j))
  Ep.link.stays(Cs.c(top, l, h), v2, a, j, hj, x, Ep.fits30(a, Ep.Fp(top), fi), Ep.out.far(a, Ep.Fp(top), l, h, fi), tc, Equal.trans(Maybe<&2, U32>, Me.Read(v2, 0, i), Me.Read(v1, 0, i), Some{x}, Wa.read0(v1, v2, Wa.same0(Nr.Cs2(l, h, P(b)), v1, tb, {==}), i), e))

def Links(+v: Mm.Buffers, +two: Nat, +id: Nat) -> Data:
  Gc.And(S.Link.is(v, two, 17, 1), Gc.And(S.Link.is(v, two, 64, S.Bytes(id)), Gc.And(S.Link.is(v, two, 65, 3), S.Link.is(v, two, G.At.own(), S.Bytes(id)))))

def links(+u1: Mm.Buffers, +two: Nat, +top: Nat, +id: Nat, +b: Nat, +l: U32, +h: U32, +g: Stay(u1, two, top, id, b, l, h), x: Links(V1(u1, two, id), two, id)) -> Links(V3(u1, two, top, id, b, l, h), two, id):
  (x1, (x2, (x3, x4))) = x
  (link(u1, two, top, id, b, l, h, 17n, {==}, 1, g, x1), (link(u1, two, top, id, b, l, h, 64n, {==}, S.Bytes(id), g, x2), (link(u1, two, top, id, b, l, h, 65n, {==}, 3, g, x3), link(u1, two, top, id, b, l, h, 102n, {==}, S.Bytes(id), g, x4))))

def space(+n: Lr.Nums, +s: S.Space, +u1: Mm.Buffers, +two: Nat, +top: Nat, +id: Nat, +b: Nat, +l: U32, +h: U32, g: Stay(u1, two, top, id, b, l, h), x: S.Space.at(n, u1, s)) -> S.Space.at(n, V3(u1, two, top, id, b, l, h), s):
  (+ta, (+tb, (+tc, +fi))) = g
  +a = Sl.Slice.links(two)
  +v1 = V1(u1, two, id)
  +v2 = V2(u1, two, id, b, l, h)
  Cc.space(n, s, Cs.c(top, l, h), v2, Ep.out.locals(a, Ep.Fp(top), l, h, fi), tc, Wa.space0(n, v1, v2, Wa.same0(Nr.Cs2(l, h, P(b)), v1, tb, {==}), s, Cc.space(n, s, Cs.a(two, id), u1, Ep.out.links(a, Ep.Fp(top), S.Bytes(id), fi), ta, x)))

# What was written
# ----------------

def written(+u1: Mm.Buffers, +two: Nat, +top: Nat, +id: Nat, +b: Nat, +l: U32, +h: U32, g: Stay(u1, two, top, id, b, l, h)) -> J.Writes(u1, V3(u1, two, top, id, b, l, h), E.Rest.links(two, top), [P(b), U32.inc(P(b))]):
  (+ta, (+tb, (+tc, _))) = g
  +c1 = {Cs.a(two, id) : St.Stores()}
  +c2 = {Nr.Cs2(l, h, P(b)) : St.Stores()}
  +c3 = {Cs.c(top, l, h) : St.Stores()}
  +c12 = {List.append(&2, St.Store, c2, c1) : St.Stores()}
  (List.append(&2, St.Store, c3, c12), ({==}, (T.there.app(c3, c12, u1, tc, T.there.app(c2, c1, u1, tb, ta)),
    (Inl{({==}, Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}})}, (Inl{({==}, Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}})}, (Inl{({==}, Inr{Inr{Inr{Inr{Inl{{==}}}}}})}, (Inl{({==}, Inr{Inr{Inr{Inl{{==}}}}})},
      (Inr{({==}, Inr{Inl{Oi.u32.inc_eq(P(b))}})}, (Inr{({==}, Inl{{==}})},
        (Inl{({==}, Inr{Inr{Inl{{==}}}})}, (Inl{({==}, Inr{Inl{{==}}})}, (Inl{({==}, Inl{{==}})}, Unit{}))))))))))))

# The variables
# -------------

def All.vars() -> List<&2, U32>:
  [G.Ent(), G.Fc(), G.Ripe(), G.Ready(), G.U0(), G.Join(), G.T2(), Ma.Sp(), Ma.Fp(), Ma.Alt(), Ma.Pc(), Ma.Acc()]

def sets(+vs: List<&2, U32>, +ws1: List<&2, U32>, +l: U32, +h: U32, +top: Nat, +b: Nat, +at: U32, g: J.Sets(E.Named.vars(vs, l, h), ws1, [G.T()])) -> J.Sets(vs, Le.Puts(X(top, b, at), ws1), E.Enter.vars()):
  +ws = {Le.Puts(X(top, b, at), ws1) : List<&2, U32>}
  T.sets.then(vs, E.Named.vars(vs, l, h), ws, [G.GL(), G.GH()], List.append(&2, U32, [G.T()], All.vars()), ([Le.Known{G.GH(), h}, Le.Known{G.GL(), l}], ({==}, ({==}, {==}))),
    T.sets.then(E.Named.vars(vs, l, h), ws1, ws, [G.T()], All.vars(), g, (X(top, b, at), ({==}, ({==}, {==})))))

def cpu(+ws1: List<&2, U32>, +top: Nat, +b: Nat, +at: U32, +r: Le.Room(ws1)) -> E.Cpu(Le.Puts(X(top, b, at), ws1), top, at):
  +xs = {X(top, b, at) : Le.Sets()}
  ((%Oi.u32.inc_eq(at) : S.Vars.has(Le.Puts(xs, ws1), Ma.Pc(), _); Le.knows(xs, ws1, Ma.Pc(), U32.add(at, 1), r, {==}, {==})), (Le.knows(xs, ws1, Ma.Fp(), Gr.U(Ep.Fp(top)), r, {==}, {==}), (Le.knows(xs, ws1, Ma.Alt(), Gr.U(Fr0.Alt(1n, top, False{})), r, {==}, {==}),
    (Le.knows(xs, ws1, Ma.Sp(), 1, r, {==}, {==}), Le.knows(xs, ws1, Ma.Acc(), 4294967295, r, {==}, {==})))))

# The state after it
# ------------------

def Goal(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +c: S.Cells, +s: S.Space, +u1: Mm.Buffers, +w: Nt.Wd, +at: U32) -> Type:
  Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, u => Sigma<List<&2, Nt.Wd>, m =>
    J.Runs(G.Enter(), vs, v, ws, u) & E.Works(id, o, fs, ws, u, n, ms, two, S.Cells.with(c, m), s) & E.Cpu(ws, top, at) & Ls.Words(E.Words(w), n, u, 0, Fr0.Fp(1n, top, False{})) & E.Trees(S.Cells.with(c, m), s, o, fs, w) &
      S.Link.is(u, two, 17, 1) & S.Vars.has(ws, G.Ripe(), 1) & S.Vars.has(ws, G.Ready(), 0) & S.Wrote(S.Cells.mem(c), m, [Gc.Spot{S.Space.watch(s, 0n), 1n}]) &
        J.Sets(vs, ws, E.Enter.vars()) & J.Writes(u1, u, E.Rest.links(two, top), [J.Root(s, 0n), U32.inc(J.Root(s, 0n))])>>>

def made(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +id: Nat, +g: Nt.Fn, +hs: Fl.Val, +be: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +rs: Gc.Regs, +ws1: List<&2, U32>, +u1: Mm.Buffers, +l: U32, +h: U32, +w: Nt.Wd, +at: U32,
  +r: Le.Room(ws1), +hr: S.Vars.has(ws1, G.Rel(), Gr.U(Sl.Slice.links(two))), +go: Stay(u1, two, top, id, b, l, h), run: J.Runs(G.Enter(), vs, v, Le.Puts(X(top, b, at), ws1), V3(u1, two, top, id, b, l, h)), li: Links(V3(u1, two, top, id, b, l, h), two, id), hw: Lr.Is(n, w, l, h),
  sp: S.Space.at(n, V3(u1, two, top, id, b, l, h), Space(start, lim, b, old, rs)), wo: Lw.Words(Mem(m, b, w), n, ms, V3(u1, two, top, id, b, l, h), 1, 0n), +ho: Shows(Mem(m, b, w), shown, g, hs, fs, w), js: J.Sets(E.Named.vars(vs, l, h), ws1, [G.T()])) ->
  Goal(n, ms, two, top, id, S.Offer{Fl.Frame{g, hs}, be}, fs, vs, v, S.Cells{m, shown, notes, ss}, Space(start, lim, b, old, rs), u1, w, at):
  (_, (_, (+tc, _))) = go
  (l17, (l64, (l65, l102))) = li
  +xs = {X(top, b, at) : Le.Sets()}
  +m2 = {Mem(m, b, w) : H.Mem()}
  (Le.Puts(xs, ws1), (V3(u1, two, top, id, b, l, h), (m2, (run,
    (((Le.knows(xs, ws1, G.Rel(), Gr.U(Sl.Slice.links(two)), r, {==}, hr), (Le.knows(xs, ws1, G.Ent(), 1, r, {==}, {==}), (Le.knows(xs, ws1, G.Fc(), 1, r, {==}, {==}), Le.knows(xs, ws1, G.Join(), 1, r, {==}, {==})))),
      ((l64, (l65, l102)), ((seen(m, shown, b, w, g, hs, fs, ho), Unit{}), (sp, wo)))),
    (cpu(ws1, top, b, at, r), (Ep.words(n, Ep.Fp(top), w, l, h, V2(u1, two, id, b, l, h), hw, tc), ((Inl{({==}, {==})}, (ho, Unit{})), (l17, (Le.knows(xs, ws1, G.Ripe(), 1, r, {==}, {==}), (Le.knows(xs, ws1, G.Ready(), 0, r, {==}, {==}),
      (wrote(m, b, w), (sets(vs, ws1, l, h, top, b, at, js), written(u1, two, top, id, b, l, h, go))))))))))))))
