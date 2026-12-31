# Top after a lane has entered
# ============================
#
# The proof of Enter.top of ./lanes_enter.bend: there is one entry, the own work. Top counts it for the collector, and reads its frame and its phase again.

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
import ../../../../Compiler/Native/calls.bend as Nc
import ../../Machine/proofs/rows.bend as Ro
import ./lanes_note_law.bend as Nl
import ./lanes_enter.bend as E

# The run
# -------

def Kn(+rl: U32, +a: U32, +rp: U32, +sp: U32, +rd: U32) -> Le.Sets():
  [Le.Known{G.Ent(), 1}, Le.Known{G.Fc(), 1}, Le.Known{G.Rel(), rl}, Le.Known{G.Aged(), a}, Le.Known{G.Ripe(), rp}, Le.Known{G.Spec(), sp}, Le.Known{G.Ready(), rd}]

def Us(+rl: U32, +a: U32, +rp: U32, +sp: U32, +rd: U32) -> Le.Sets():
  Con{Le.Known{G.Ripe(), Me.Pick(Me.Bit(U32.is_lt(1, rp)), 1, rp)}, Con{Le.Known{G.Fc(), 1}, Con{Le.Known{G.Aged(), Me.Pick(Me.Bit(U32.is_lt(1, a)), 1, a)}, Kn(rl, a, rp, sp, rd)}}}

# the writes
def Cs(+z: U32) -> St.Stores():
  [St.Store{1, z, 1}]

def Spec.v(+rl: U32, +a: U32, +rp: U32, +sp: U32, +rd: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +z: U32) -> U32:
  Nr.Val(Ma.Or0(Ma.Ge(G.V(G.Ent()), G.V(G.Spec())), G.V(G.Spec())), Us(rl, a, rp, sp, rd), vs, Cs(z), v)

# what is set, before what was known
def Ys(+a: U32, +rp: U32, +sv: U32, +rv: U32, +l: U32, +r: Le.Sets()) -> Le.Sets():
  Con{Le.Known{G.Phase(), 3}, Con{Le.Known{G.Watch(), l}, Con{Le.Known{G.Phase(), 0}, Con{Le.Known{G.Watch(), 4294967295}, Con{Le.Known{G.Ready(), rv}, Con{Le.Known{G.Spec(), sv}, Con{Le.Known{G.Ripe(), Me.Pick(Me.Bit(U32.is_lt(1, rp)), 1, rp)}, Con{Le.Known{G.Fc(), 1}, Con{Le.Known{G.Aged(), Me.Pick(Me.Bit(U32.is_lt(1, a)), 1, a)}, r}}}}}}}}}

def End(+rl: U32, +a: U32, +rp: U32, +sp: U32, +rd: U32, +l: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +z: U32) -> R.End():
  Some{Me.St{Le.Puts(Ys(a, rp, Spec.v(rl, a, rp, sp, rd, vs, v, z), U32.and(rd, Nr.Mask(1)), l, Kn(rl, a, rp, sp, rd)), vs), St.After(Cs(z), v)}}

def seen(+l: U32, +p: U32, +z: U32, +v: Mm.Buffers, n1: {U32.is_eq(z, p) == False{} : Bool}, hl: {Me.Read(v, 1, p) == Some{l} : Maybe<&2, U32>}) -> {St.Get(Cs(z), v, 1, p) == Some{l} : Maybe<&2, U32>}:
  %Equal.sym(Bool, U32.is_eq(z, p), False{}, n1) : {Bool.pick(Maybe<&2, U32>, _, Some{1}, Me.Read(v, 1, p)) == Some{l} : Maybe<&2, U32>}
  hl

# r: the register that says where the memory of the lane starts, the word b; p: where the frame is; z: where the count goes; l: the frame
def run(+rl: U32, +a: U32, +rp: U32, +sp: U32, +rd: U32, +l: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +r: U32, +b: U32, +p: U32, +z: U32, +room: Le.Room(vs), +hr: {Me.Read(v, 0, G.Reg.base()) == Some{r} : Maybe<&2, U32>}, +hb: Nr.Reg.shr(r, b), ep: {Nr.At.root(b, 0) == p : U32}, ez: {U32.sub(b, 1920) == z : U32},
  +i: W.In(v, 1, z), n1: {U32.is_eq(z, p) == False{} : Bool}, hl: {Me.Read(v, 1, p) == Some{l} : Maybe<&2, U32>}, h3: {Me.Read(v, 0, U32.add(rl, 65)) == Some{3} : Maybe<&2, U32>}) -> T.Go(G.Top(), Kn(rl, a, rp, sp, rd), vs, Nil{}, v, End(rl, a, rp, sp, rd, l, vs, v, z)):
  +u1 = {Kn(rl, a, rp, sp, rd) : Le.Sets()}
  +c = {Cs(z) : St.Stores()}
  +t = {(i, Unit{}) : St.There(c, v)}
  +sv = Spec.v(rl, a, rp, sp, rd, vs, v, z)
  +rv = U32.and(rd, Nr.Mask(1))
  +fin = End(rl, a, rp, sp, rd, l, vs, v, z)
  +u2 = {Con{Le.Known{G.Aged(), Me.Pick(Me.Bit(U32.is_lt(1, a)), 1, a)}, u1} : Le.Sets()}
  +u3 = {Con{Le.Known{G.Fc(), 1}, u2} : Le.Sets()}
  +u4 = {Us(rl, a, rp, sp, rd) : Le.Sets()}
  +u5 = {Con{Le.Known{G.Spec(), sv}, u4} : Le.Sets()}
  +u6 = {Con{Le.Known{G.Ready(), rv}, u5} : Le.Sets()}
  +u7 = {Con{Le.Known{G.Watch(), 4294967295}, u6} : Le.Sets()}
  +u8 = {Con{Le.Known{G.Phase(), 0}, u7} : Le.Sets()}
  +u9 = {Con{Le.Known{G.Watch(), l}, u8} : Le.Sets()}
  +dp = {Ma.Let(G.Phase(), G.M(G.Last(1)), Ma.End()) : Sh.Code}
  +d9 = {G.When(Ma.Eq(G.V(G.Ent()), G.V(G.Fc())), dp) : Sh.Code}
  +d8 = {Ma.Let(G.Watch(), Sh.Exp.at{1, G.Root(Ma.Sub(G.V(G.Ent()), G.K(1)))}, d9) : Sh.Code}
  +d7 = {Ma.Let(G.Phase(), G.K(0), G.When(G.V(G.Ent()), d8)) : Sh.Code}
  +d6 = {Ma.Let(G.Watch(), G.None32(), d7) : Sh.Code}
  +d5 = {Ma.Let(G.Ready(), Nr.Masks(), d6) : Sh.Code}
  +d4 = {Ma.Let(G.Spec(), Ma.Or0(Ma.Ge(G.V(G.Ent()), G.V(G.Spec())), G.V(G.Spec())), d5) : Sh.Code}
  +d3 = {Ma.Let(G.Ripe(), Nr.Less(G.Ripe()), d4) : Sh.Code}
  +d2 = {Ma.Let(G.Fc(), Nr.Less(G.Fc()), d3) : Sh.Code}
  T.go.put(1, Ma.Sub(Ma.Shr(G.Reg(G.Reg.base()), 2), G.K(1920)), G.V(G.Ent()), Ma.Let(G.Aged(), Nr.Less(G.Aged()), d2), u1, vs, Nil{}, v, z, 1, fin, room, {==}, Unit{},
    (%ez : T.Ev(Ma.Sub(Ma.Shr(G.Reg(G.Reg.base()), 2), G.K(1920)), u1, vs, Nil{}, v, _);
      T.ev.op(Sh.Bin.sub{}, Ma.Shr(G.Reg(G.Reg.base()), 2), G.K(1920), u1, vs, Nil{}, v, b, 1920, U32.sub(b, 1920), T.ev.op(Sh.Bin.shr{}, G.Reg(G.Reg.base()), G.K(2), u1, vs, Nil{}, v, r, 2, b, T.ev.at(0, G.K(G.Reg.base()), u1, vs, Nil{}, v, G.Reg.base(), r, {==}, hr), {==}, hb), {==}, {==})), {==}, i,
  T.go.set(G.Aged(), Nr.Less(G.Aged()), d2, u1, vs, c, v, Me.Pick(Me.Bit(U32.is_lt(1, a)), 1, a), fin, room, {==}, t, {==},
  T.go.set(G.Fc(), Nr.Less(G.Fc()), d3, u2, vs, c, v, 1, fin, room, {==}, t, {==},
  T.go.set(G.Ripe(), Nr.Less(G.Ripe()), d4, u3, vs, c, v, Me.Pick(Me.Bit(U32.is_lt(1, rp)), 1, rp), fin, room, {==}, t, {==},
  T.go.set(G.Spec(), Ma.Or0(Ma.Ge(G.V(G.Ent()), G.V(G.Spec())), G.V(G.Spec())), d5, u4, vs, c, v, sv, fin, room, {==}, t, {==},
  T.go.set(G.Ready(), Nr.Masks(), d6, u5, vs, c, v, rv, fin, room, {==}, t, Nr.mask(u5, vs, c, v, rd, 1, {==}, {==}),
  T.go.set(G.Watch(), G.None32(), d7, u6, vs, c, v, 4294967295, fin, room, {==}, t, {==},
  T.go.set(G.Phase(), G.K(0), G.When(G.V(G.Ent()), d8), u7, vs, c, v, 0, fin, room, {==}, t, {==},
  T.go.yes(G.V(G.Ent()), d8, u8, vs, c, v, 1, fin, room, {==}, t, {==}, {==},
  T.go.set(G.Watch(), Sh.Exp.at{1, G.Root(Ma.Sub(G.V(G.Ent()), G.K(1)))}, d9, u8, vs, c, v, l, fin, room, {==}, t,
    T.ev.at(1, G.Root(Ma.Sub(G.V(G.Ent()), G.K(1))), u8, vs, c, v, p, l, (%ep : T.Ev(G.Root(Ma.Sub(G.V(G.Ent()), G.K(1))), u8, vs, c, v, _); Nr.root(Ma.Sub(G.V(G.Ent()), G.K(1)), u8, vs, c, v, r, b, 0, hr, hb, {==})), seen(l, p, z, v, n1, hl)),
  T.go.yes(Ma.Eq(G.V(G.Ent()), G.V(G.Fc())), dp, u9, vs, c, v, 1, fin, room, {==}, t, {==}, {==},
  T.go.set(G.Phase(), G.M(G.Last(1)), Ma.End(), u9, vs, c, v, 3, fin, room, {==}, t, T.ev.at(0, Ma.Add(G.V(G.Rel()), G.Last(1)), u9, vs, c, v, U32.add(rl, 65), 3, {==}, h3), {==}))))))))))))

# The memory
# ----------

def Puts(+b: Nat) -> List<&2, S.Put>:
  [S.Put{b, Nt.Wd.raw{Nil{}}}]

def Mem(+m: H.Mem(), +b: Nat) -> H.Mem():
  Nt.Wds.set(m, b, Nt.Wd.raw{Nil{}})

def area(+start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay) -> S.Puts.in(Puts(b), Wa.Area(S.Space{start, lim, Nat.add(960n, b), old, r, y})):
  +ar = {Wa.Area(S.Space{start, lim, Nat.add(960n, b), old, r, y}) : H.Spots()}
  Wa.snd(S.In(ar, Nl.Spot(b, 0n), 1n), S.Puts.in(Puts(b), ar), Nl.in.area(start, lim, b, old, r, y, 0n, Nt.Wd.raw{Nil{}}, {==}))

def grows(+m: H.Mem(), +b: Nat, +hb: Gc.Le(64n, b)) -> Ah.Grows(m, Mem(m, b)):
  Inl{Wa.get.other(Puts(b), m, Nt.Flat.at(), (Wa.ne.above(Nt.Flat.at(), b, K.le.trans(2n, 64n, b, {==}, hb)), Unit{}))}

def wrote(+m: H.Mem(), +b: Nat) -> S.Wrote(m, Mem(m, b), [Gc.Spot{Nat.sub(Nl.Spot(b, 0n), 1n), 1n}]):
  %Equal.sym(Nat, Nat.sub(Nat.add(b, 0n), 0n), Nat.add(b, 0n), Nl.sub.none(Nat.add(b, 0n))) : S.Wrote(m, Mem(m, b), [Gc.Spot{_, 1n}])
  %Equal.sym(Nat, Nat.add(b, 0n), b, K.add.zero(b)) : S.Wrote(m, Mem(m, b), [Gc.Spot{_, 1n}])
  (Puts(b), ({==}, (Inl{(K.le.refl(b), K.le.refl(1n+b))}, Unit{})))

def words(+m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +b: Nat, +q: Nat, +le: Nl.Long(b, q), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +i: W.In(v, 1, Ls.At(b)), x: Lw.Words(m, n, ms, v, 1, 0n)) -> Lw.Words(Mem(m, b), n, ms, St.After(Cs(Ls.At(b)), v), 1, 0n):
  +c = {Cs(Ls.At(b)) : St.Stores()}
  +u = St.After(c, v)
  Wa.put(m, b, n, ms, c, v, q, Nt.Wd.raw{Nil{}}, (i, Unit{}), fq, pg, (({==}, Inl{{==}}), Unit{}), Nl.long.low(b, q, le),
    Wa.blank(n, ms, u, q, b, fq, Equal.trans(Maybe<&2, U32>, W.Size(u, 1), W.Size(v, 1), Some{U32.mul(U32.from_nat(q), 16384)}, St.after.size(c, v, 1, (i, Unit{})), pg), Nl.long.low(b, q, le)), x)

# The law
# -------

def Goal(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +c: S.Cells, +s: S.Space) -> Type:
  Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, u => Sigma<List<&2, Nt.Wd>, m =>
    J.Runs(G.Top(), vs, v, ws, u) & J.Tracks(Some{S.Own{id, o, fs}}, Nil{}, Nil{}, True{}, True{}, ws, u, n, ms, two, S.Cells.with(c, m), s) & S.Wrote(S.Cells.mem(c), m, [Gc.Spot{Nat.sub(S.Space.watch(s, 0n), 1n), 1n}]) &
      J.Sets(vs, ws, J.Note.vars()) & J.Writes(v, u, Nil{}, [U32.sub(J.Root(s, 0n), 2)])>>>

def made(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +lane: Nat, +id: Nat, +f: Fl.Frame, +be: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +q: Nat, +l: U32, +room: Le.Room(vs), +ho: S.Vars.has(vs, G.On(), 1), +hb: Gc.Le(64n, b),
  +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +he: S.Vars.has(vs, G.Ent(), 1), +hf: S.Vars.has(vs, G.Fc(), 1), +hj: S.Vars.has(vs, G.Join(), 1),
  +l64: S.Link.is(v, two, 64, S.Bytes(id)), +l65: S.Link.is(v, two, 65, 3), +l102: S.Link.is(v, two, G.At.own(), S.Bytes(id)), wa: S.Watched.at([Con{f, fs}], m, y, shown, Nl.Spot(b, 0n)), +sp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), wo: Lw.Words(m, n, ms, v, 1, 0n), +hl: {Me.Read(v, 1, Ls.At(Nl.Spot(b, 0n))) == Some{l} : Maybe<&2, U32>}) ->
  Goal(n, ms, two, id, S.Offer{f, be}, fs, vs, v, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}):
  +s = {S.Space{start, lim, Nat.add(960n, b), old, r, y} : S.Space}
  +own = {Some{S.Own{id, S.Offer{f, be}, fs}} : Maybe<&2, S.Own>}
  +rl = Gr.U(Sl.Slice.links(two))
  +p = Ls.At(Nl.Spot(b, 0n))
  +z = Ls.At(b)
  +a = T.D(vs, G.Aged())
  +rp = T.D(vs, G.Ripe())
  +sc = T.D(vs, G.Spec())
  +rd = T.D(vs, G.Ready())
  +kn = {Kn(rl, a, rp, sc, rd) : Le.Sets()}
  +xs = {Ys(a, rp, Spec.v(rl, a, rp, sc, rd, vs, v, z), U32.and(rd, Nr.Mask(1)), l, Nil{}) : Le.Sets()}
  +ws = {Le.Puts(xs, vs) : List<&2, U32>}
  +c = {Cs(z) : St.Stores()}
  +u = St.After(c, v)
  +i = K.p2.fst(W.In(v, 1, z), W.In(v, 1, U32.add(z, 1)), Rf.buf.in.slot(v, 1, q, b, pg, fq, Nl.long.low(b, q, le)))
  +t = {(i, Unit{}) : St.There(c, v)}
  +e0 = Wa.same0(c, v, t, {==})
  +lt = {Li.le([b], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}, Unit{}, {==}) : Gc.Le(1n+b, Nl.Spot(b, 0n))}
  +n1 = Nl.places(b, Nl.Spot(b, 0n), Wa.fits31(b, q, fq, Wa.before(b, Nl.P(q), Nl.long.low(b, q, le))), Wa.fits31(Nl.Spot(b, 0n), q, fq, Wa.before(Nl.Spot(b, 0n), Nl.P(q), Nl.long.spot(b, 0n, q, {==}, le))), lt)
  +kp = Wa.keeps(Tune.layout(), m, shown, notes, ss, lane, s, of, fine, Puts(b), area(start, lim, b, old, r, y))
  (ws, (u, (Mem(m, b),
    ((%Le.selfs(kn, vs, (he, (hf, (hr, (T.held(vs, G.Aged(), room, {==}), (T.held(vs, G.Ripe(), room, {==}), (T.held(vs, G.Spec(), room, {==}), (T.held(vs, G.Ready(), room, {==}), Unit{})))))))) : {Me.Code.run(G.Top(), 0, 0, 0, _, v) == Some{Me.St{Le.Puts(xs, _), u}} : R.End()};
      run(rl, a, rp, sc, rd, l, vs, v, Cd.Low8(Nat.add(960n, b)), Ls.At(Nat.add(960n, b)), p, z, room, Nl.base(n, v, start, lim, b, old, r, y, sp), Nl.base.shr(b, q, fq, le), Nl.root(b, 0n), Nl.count(b), i, n1, hl, l65)),
    (((Le.knows(xs, vs, G.Rel(), rl, room, {==}, hr), (Le.knows(xs, vs, G.On(), 1, room, {==}, ho), (Le.knows(xs, vs, G.Ent(), 1, room, {==}, he), (Le.knows(xs, vs, G.Fc(), 1, room, {==}, {==}), Le.knows(xs, vs, G.Join(), 1, room, {==}, hj))))),
      ((l, (Equal.trans(Maybe<&2, U32>, Me.Read(u, 1, p), St.Get(c, v, 1, p), Some{l}, St.get(c, v, 1, p, t), seen(l, p, z, v, n1, hl)), (Le.knows(xs, vs, G.Watch(), l, room, {==}, {==}), Inl{({==}, (3, (Wa.link0(v, u, e0, two, 65, 3, l65), Le.knows(xs, vs, G.Phase(), 3, room, {==}, {==}))))}))),
      (Wa.own0(own, v, u, e0, two, (l64, (l65, l102))), (Unit{},
      (Wa.stay([Con{f, fs}], m, y, shown, Puts(b), Nl.Spot(b, 0n), kp, grows(m, b, hb), ((K.lt.ne(b, Nl.Spot(b, 0n), K.le.lt(b, Nl.Spot(b, 0n), lt)), Unit{}), Unit{}), wa),
      (Wa.space0(n, v, u, e0, s, sp), words(m, n, ms, v, b, q, le, fq, pg, i, wo))))))),
    (wrote(m, b), ((xs, ({==}, ({==}, {==}))), (c, ({==}, (t, (Inr{({==}, Inl{Nl.count.root(b)})}, Unit{})))))))))))

# the first half of the frame of the entry
def half(+n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +i: Nat, h: Lw.Has(n, ms, Nt.Wd.raw{Nil{}}, v, 1, i)) -> J.Read.some(v, 1, Ls.At(i)):
  (+l, (_, (_, (e, _)))) = h
  (l, e)

def read(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +lane: Nat, +id: Nat, +f: Fl.Frame, +be: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +q: Nat, +room: Le.Room(vs), +ho: S.Vars.has(vs, G.On(), 1), +hb: Gc.Le(64n, b),
  +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), h: J.Read.some(v, 1, Ls.At(Nl.Spot(b, 0n))), wk: E.Works(id, S.Offer{f, be}, fs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y})) ->
  Goal(n, ms, two, id, S.Offer{f, be}, fs, vs, v, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}):
  (+l, +hl) = h
  ((+hr, (+he, (+hf, +hj))), ((+l64, (+l65, +l102)), (+wa, (+sp, +wo)))) = wk
  made(n, ms, two, lane, id, f, be, fs, vs, v, m, shown, notes, ss, start, lim, b, old, r, y, q, l, room, ho, hb, fine, of, fq, pg, le, hr, he, hf, hj, l64, l65, l102, wa, sp, wo, hl)

def Under(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +lane: Nat, +id: Nat, +f: Fl.Frame, +be: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay) -> Type:
  J.Stands(lane, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}, v) -> E.Works(id, S.Offer{f, be}, fs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}) -> Goal(n, ms, two, id, S.Offer{f, be}, fs, vs, v, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y})

def opened(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +lane: Nat, +id: Nat, +f: Fl.Frame, +be: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +room: Le.Room(vs), +ho: S.Vars.has(vs, G.On(), 1), +hb: Gc.Le(64n, b),
  st: J.Stands(lane, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, v), wk: E.Works(id, S.Offer{f, be}, fs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y})) ->
  Goal(n, ms, two, id, S.Offer{f, be}, fs, vs, v, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}):
  (+fine, (+of, (+q, (+fq, (+pg, +le))))) = st
  read(n, ms, two, lane, id, f, be, fs, vs, v, m, shown, notes, ss, start, lim, b, old, r, y, q, room, ho, hb, fine, of, fq, pg, le, half(n, ms, v, Nl.Spot(b, 0n), Wa.blank(n, ms, v, q, Nl.Spot(b, 0n), fq, pg, Nl.long.spot(b, 0n, q, {==}, le))), wk)

def moved(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +lane: Nat, +id: Nat, +f: Fl.Frame, +be: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +room: Le.Room(vs), +ho: S.Vars.has(vs, G.On(), 1), +le: Gc.Le(U32.to_nat(1024), base)) ->
  Under(n, ms, two, lane, id, f, be, fs, vs, v, m, shown, notes, ss, start, lim, base, old, r, y):
  +b = Nat.sub(base, 960n)
  +eb = {K.le.sub(960n, base, K.le.trans(960n, U32.to_nat(1024), base, {==}, le)) : {Nat.add(960n, b) == base : Nat}}
  +hb = {(%Equal.sym(Nat, Nat.add(960n, b), base, eb) : Gc.Le(U32.to_nat(1024), _); le) : Gc.Le(64n, b)}
  %eb : Under(n, ms, two, lane, id, f, be, fs, vs, v, m, shown, notes, ss, start, lim, _, old, r, y)
  st => wk => opened(n, ms, two, lane, id, f, be, fs, vs, v, m, shown, notes, ss, start, lim, b, old, r, y, room, ho, hb, st, wk)

def all(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +lane: Nat, +id: Nat, o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, c: S.Cells, s: S.Space, +room: Le.Room(vs), +ho: S.Vars.has(vs, G.On(), 1), st: J.Stands(lane, c, s, v), wk: E.Works(id, o, fs, vs, v, n, ms, two, c, s)) -> Goal(n, ms, two, id, o, fs, vs, v, c, s):
  match o c s st wk:
    case S.Offer{+f, +be} S.Cells{+m, +shown, +notes, +ss} S.Space{+start, +lim, +base, +old, +r, +y} +st0 wk0:
      moved(n, ms, two, lane, id, f, be, fs, vs, v, m, shown, notes, ss, start, lim, base, old, r, y, room, ho, Nl.start.of(lane, m, shown, notes, ss, start, lim, base, old, r, y, v, st0))(st0)(wk0)

# LEMMA
def enter.top.law() -> E.Enter.top.law():
  +n => +ms => +two => +lane => +id => +o => +fs => +vs => +v => +c => +s => +long => +st => +ho => +wk => all(n, ms, two, lane, id, o, fs, vs, v, c, s, T.room(vs, long), ho, st, wk)
