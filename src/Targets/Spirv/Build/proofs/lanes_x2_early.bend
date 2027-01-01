# X2: one dispatch of the first module while control has no slices for all lanes
# =============================================================================
#
# LEMMA early, for Ahead.early of ./lanes_x2.bend. The first lane ends the dispatch where it still is before its first call, and control is as before (so the host may never give the slices); or control had the slices before the dispatch: then a
# Way begins in it, and the rest is as in lanes_solo_first.bend; or the first call comes, and the rest is as in lanes_solo_on.bend. Only the host changes the size of control, so control has the slices from the start of the dispatch on, or not at all in it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/together_marks.bend as Mz
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/rest.bend as Re
import ../../Machine/proofs/host/low.bend as Lw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_first.bend as Fi
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as A
import ./lanes_boots_host.bend as Bh
import ./lanes_solo.bend as So
import ./lanes_first_rest.bend as Fr
import ./lanes_first_turn.bend as Ft
import ./lanes_solo_turns.bend as Tn
import ./lanes_solo_first.bend as Fs
import ./lanes_solo_early.bend as Es
import ./lanes_solo_call.bend as Ca
import ./lanes_solo_on.bend as Son
import ./lanes_solo_state.bend as Sst
import ./lanes_x2.bend as X
import ./lanes_x2_zeros.bend as Ze
import ./lanes_x2_over.bend as Ov
import ./lanes_x2_two.bend as Tw
import ./lanes_x2_early_moves.bend as Mo

def Mst() -> Data:
  Maybe<&2, Me.St>

def MU() -> Data:
  Maybe<&2, U32>

# The size of control
# -------------------

def sliced.back(+two: Nat, +cs: Mm.Buffers, +cs2: Mm.Buffers, +e: Es.Same(two, cs, cs2), h: So.Sliced(two, cs2)) -> So.Sliced(two, cs):
  (+n, (s, l)) = h
  (n, (Equal.trans(MU(), W.Size(cs, 0), W.Size(cs2, 0), Some{n}, Equal.sym(MU(), W.Size(cs2, 0), W.Size(cs, 0), Es.size(two, cs, cs2, e)), s), l))

def fine(+two: Nat, +cs: Mm.Buffers, +f: A.Fits(two), h: So.Sliced(two, cs)) -> Hp.Ex(U32, n => Fi.Fine(cs, two, n)):
  (+n, (s, l)) = h
  +x = Nat.mul(64n, Sl.Slice.size(two))
  (n, (s, (K.le.trans(x, Nat.add(x, 64n), U32.to_nat(n), K.le.add(x, 64n), l), f)))

def behind(+g: N.Prog, +cs: Mm.Buffers, h: X.Blanks(True{}, g, cs), f: Hp.Ex(U32, n => Fi.Fine(cs, N.Prog.two(g), n))) -> Fi.Behind(cs, N.Prog.two(g)):
  (+n, (+s, (_, z))) = h
  (+m, (+r, (l, _))) = f
  +two = N.Prog.two(g)
  +e = {K.some.inj(U32, m, n, Equal.trans(MU(), Some{m}, W.Size(cs, 0), Some{n}, Equal.sym(MU(), W.Size(cs, 0), Some{m}, r), s)) : {m == n : U32}}
  Mo.blank.less(Nat.mul(64n, Sl.Slice.size(two)), U32.to_nat(n), Sl.Slice.links(two), cs, (%e : Gc.Le(Nat.mul(64n, Sl.Slice.size(two)), U32.to_nat(_)); l), z)

# control has the slices at cs2, so it had them at the start
def wide(+g: N.Prog, +cs: Mm.Buffers, +cs2: Mm.Buffers, +fw: A.Fits(N.Prog.two(g)), +e: Es.Same(N.Prog.two(g), cs, cs2), +bl: X.Blanks(True{}, g, cs), +sl: So.Sliced(N.Prog.two(g), cs2)) -> Ov.Wide(N.Prog.two(g), cs):
  +f = {fine(N.Prog.two(g), cs, fw, sliced.back(N.Prog.two(g), cs, cs2, e, sl)) : Hp.Ex(U32, n => Fi.Fine(cs, N.Prog.two(g), n))}
  ((f, sliced.back(N.Prog.two(g), cs, cs2, e, sl)), behind(g, cs, bl, f))

def rest(+g: N.Prog, +cs: Mm.Buffers, h: Ov.Wide(N.Prog.two(g), cs)) -> A.Rest(g, 0, 0, 1n, cs):
  ((f, _), b) = h
  Ze.rest(g, cs, f, b)

# the words of the first lane at cs2
def blank(+g: N.Prog, +cs: Mm.Buffers, +cs2: Mm.Buffers, +fw: A.Fits(N.Prog.two(g)), +e: Es.Same(N.Prog.two(g), cs, cs2), h: Ov.Wide(N.Prog.two(g), cs), +sl: So.Sliced(N.Prog.two(g), cs2)) -> So.Blank(Fi.Slice(cs2, 0n, N.Prog.two(g)), N.Prog.two(g)):
  (_, b) = h
  +two = N.Prog.two(g)
  Ze.blank(Fi.Slice(cs2, 0n, two), two, Ze.zeros(cs2, two, fine(two, cs2, fw, sl), Sst.blank(two, cs, cs2, Mo.tail(two, cs, cs2, fw, e), b)))

# A Way begins
# ------------

# the loop stops right where control has the slices
def halted(+z: X.Fixed, +b: Bool, +k: Nat, +o: B.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +vs: B.Vars(), +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +a: {Md.Load(cs) == Some{Me.St{vs, cs}} : Mst()}, +bl: X.Blanks(True{}, X.Fixed.g(z), cs), uses: @+n: Nat -> Ca.Uses(n, X.Fixed.g(z), X.Fixed.x(z), s), +co: B.Code.there(X.Fixed.g(z), X.Fixed.x(z), cs), +sz: Ov.Sized(z, cs), lw: Ov.Once(o, z, s, xs), +j: Nat, +ws: B.Vars(), +y: S.Cpu, +cs2: Mm.Buffers, +q: U32, +le: Gc.Le(1n+j, k), +l: {Tn.Loop(m, vs, cs) == Some{Me.St{ws, cs2}} : Mst()}, +cpu: S.Vars.cpu(ws, y), +st: S.Control.is(cs2, 0, q),
  +e: Es.Same(N.Prog.two(X.Fixed.g(z)), cs, cs2), +five: S.Control.is(cs2, 5, 0), h: So.Begins(j, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, Tn.Asked(q), o, xs, y, cs2)) -> Ov.Out(z, b, k, o, s, xs, m, cs):
  (((+c, +sl), +mem), f) = h
  +two = N.Prog.two(X.Fixed.g(z))
  +wd = {wide(X.Fixed.g(z), cs, cs2, fw, e, bl, sl) : Ov.Wide(two, cs)}
  +w = Fi.Slice(cs2, 0n, two)
  +vw = {Ze.view(cs2, two, fine(two, cs2, fw, sl)) : S.View.of(cs2, 0n, two, w)}
  +sh = Mo.shared(two, w, cs2, vw)
  +g5 = {Fs.writes(y, w, Fs.big(two, cs2, w, fw, vw)) : Fs.Wrote5(y, w)}
  +sv = Fs.links.saves(two, y, w, fw, g5)
  Tw.way.of(z, b, k, o, s, xs, m, cs, uses, co, sz, lw, fw, wd, Inl{Fs.stops.of(j, k, X.Fixed.driver(z), o, X.Fixed.g(z), X.Fixed.x(z), s, 0, 1n, xs, m, cs, w, ws, y, w, cs2, q, fw, g5, le, Equal.trans(Mst(), Fs.Works(m, cs), Tn.Loop(m, vs, cs), Some{Me.St{ws, cs2}}, Fs.works(m, cs, vs, a), l), Mo.word(two, w, cs2, 0n, q, vw, {==}, st), Tn.same.refl(two, w), Mo.tail(two, cs, cs2, fw, e),
    Mo.count(two, w, cs2, vw, sh, c), Mo.five(two, w, cs2, vw, five), blank(X.Fixed.g(z), cs, cs2, fw, e, wd, sl), rest(X.Fixed.g(z), cs, wd), Mo.memory(w, cs2, sh, mem), f(w)(vw), Ft.both(Ma.Machine.save(), two, ws, w, cs2, ws, Fs.Saves(y, w), fw, {==}, vw, Fs.save(y, ws, w, cpu, g5), sv), sv)})

def shares.to(+w: Mm.Buffers, +v: Mm.Buffers, +cs: Mm.Buffers, a: Fs.Shares(v, cs), b: Fs.Shares(w, v)) -> Fs.Shares(w, cs):
  (a3, (a1, a2)) = a
  (b3, (b1, b2)) = b
  (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, 3), Mm.Buffers.at(v, 3), Mm.Buffers.at(cs, 3), b3, a3), (Equal.trans(MU(), W.Size(w, 1), W.Size(v, 1), W.Size(cs, 1), b1, a1), Equal.trans(MU(), W.Size(w, 2), W.Size(v, 2), W.Size(cs, 2), b2, a2)))

def halted.if(start: Bool, +z: X.Fixed, +b: Bool, +k: Nat, +o: B.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +vs: B.Vars(), +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +a: {Md.Load(cs) == Some{Me.St{vs, cs}} : Mst()}, uses: @+n: Nat -> Ca.Uses(n, X.Fixed.g(z), X.Fixed.x(z), s), +co: B.Code.there(X.Fixed.g(z), X.Fixed.x(z), cs), +sz: Ov.Sized(z, cs), lw: Ov.Once(o, z, s, xs), +j: Nat, +ws: B.Vars(), +y: S.Cpu, +cs2: Mm.Buffers, +q: U32, +le: Gc.Le(1n+j, k), +l: {Tn.Loop(m, vs, cs) == Some{Me.St{ws, cs2}} : Mst()}, +cpu: S.Vars.cpu(ws, y), +st: S.Control.is(cs2, 0, q),
  +e: Es.Same(N.Prog.two(X.Fixed.g(z)), cs, cs2), +five: S.Control.is(cs2, 5, 0), +bl: X.Blanks(start, X.Fixed.g(z), cs), h: So.Begins.if(start, j, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, Tn.Asked(q), o, xs, y, cs2)) -> Ov.Out(z, b, k, o, s, xs, m, cs):
  match start bl h:
    case True{} +bl x:
      halted(z, b, k, o, s, xs, m, cs, vs, fw, a, bl, uses, co, sz, lw, j, ws, y, cs2, q, le, l, cpu, st, e, five, x)
    case False{} _ no:
      Bh.never(Ov.Out(z, b, k, o, s, xs, m, cs), no)

# what the rest of the loop gives, from cs2 on, with n passes left. w: the view of cs2
def after(+z: X.Fixed, +b: Bool, +k: Nat, +o: B.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +vs: B.Vars(), +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +a: {Md.Load(cs) == Some{Me.St{vs, cs}} : Mst()}, +bl: X.Blanks(True{}, X.Fixed.g(z), cs), uses: @+n: Nat -> Ca.Uses(n, X.Fixed.g(z), X.Fixed.x(z), s), +co: B.Code.there(X.Fixed.g(z), X.Fixed.x(z), cs), +sz: Ov.Sized(z, cs), lw: Ov.Once(o, z, s, xs), +wd: Ov.Wide(N.Prog.two(X.Fixed.g(z)), cs), +ws: B.Vars(), +cs2: Mm.Buffers, +w: Mm.Buffers, +n: Nat, +j: Nat, +lk: Gc.Le(j, k), +l: {Tn.Loop(m, vs, cs) == Tn.Loop(n, ws, cs2) : Mst()}, +t: Fr.Tail(N.Prog.two(X.Fixed.g(z)), cs, cs2), +bw: So.Blank(w, N.Prog.two(X.Fixed.g(z))), +mem: B.Memory(w), +sh: Fs.Shares(w, cs),
  h: Tn.After(j, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, o, xs, n, ws, w, cs2)) -> Ov.Out(z, b, k, o, s, xs, m, cs):
  match h:
    case Inl{Tuple{+us, Tuple{+y, Tuple{+w3, Tuple{+cs3, Tuple{+q, Tuple{+i, Tuple{Tuple{+l3, Tuple{Tuple{_, +cpu}, Tuple{+st, Tuple{Tuple{sa, Tuple{+vw, t3}}, Tuple{c, Tuple{five, le}}}}}}, wy}}}}}}}}:
      +two = N.Prog.two(X.Fixed.g(z))
      +g5 = {Fs.writes(y, w3, Fs.big(two, cs3, w3, fw, vw)) : Fs.Wrote5(y, w3)}
      +sv = Fs.links.saves(two, y, w3, fw, g5)
      Tw.way.of(z, b, k, o, s, xs, m, cs, uses, co, sz, lw, fw, wd, Inl{Fs.stops.of(i, k, X.Fixed.driver(z), o, X.Fixed.g(z), X.Fixed.x(z), s, 0, 1n, xs, m, cs, w, us, y, w3, cs3, q, fw, g5, K.le.trans(1n+i, j, k, le, lk), Equal.trans(Mst(), Fs.Works(m, cs), Tn.Loop(m, vs, cs), Some{Me.St{us, cs3}}, Fs.works(m, cs, vs, a), Equal.trans(Mst(), Tn.Loop(m, vs, cs), Tn.Loop(n, ws, cs2), Some{Me.St{us, cs3}}, l, l3)), st, sa,
        Bh.both.trans(Nat.sub(Nat.mul(N.Lanes.most(), Sl.Slice.size(two)), Sl.Slice.links(two)), cs, cs2, cs3, Sl.Slice.links(two), t, t3), c, five, bw, rest(X.Fixed.g(z), cs, wd), mem, wy, Ft.both(Ma.Machine.save(), two, us, w3, cs3, us, Fs.Saves(y, w3), fw, {==}, vw, Fs.save(y, us, w3, cpu, g5), sv), sv)})
    case Inr{Tuple{+us, Tuple{+y, Tuple{+w3, Tuple{+cs3, Tuple{+i, Tuple{+p, Tuple{Tuple{+l3, Tuple{rn, Tuple{Tuple{Tuple{+b1, +b2}, Tuple{+vw, +t3}}, Tuple{c, e}}}}, x}}}}}}}}:
      +two = N.Prog.two(X.Fixed.g(z))
      +t4 = {Bh.both.trans(Nat.sub(Nat.mul(N.Lanes.most(), Sl.Slice.size(two)), Sl.Slice.links(two)), cs, cs2, cs3, Sl.Slice.links(two), t, t3) : Fr.Tail(two, cs, cs3)}
      Tw.way.of(z, b, k, o, s, xs, m, cs, uses, co, sz, lw, fw, wd, Inr{(us, (y, (w3, (cs3, (i, (p, ((Equal.trans(Mst(), Fs.Works(m, cs), Tn.Loop(m, vs, cs), Tn.Loop(p, us, cs3), Fs.works(m, cs, vs, a), Equal.trans(Mst(), Tn.Loop(m, vs, cs), Tn.Loop(n, ws, cs2), Tn.Loop(p, us, cs3), l, l3)),
        (rn, (((vw, (t4, Fs.shares(w, w3, cs, b2, sh))), (Fs.blank(two, w, w3, b1, bw), Fr.rest(X.Fixed.g(z), 0, 0, 1n, cs, cs3, t4, (w3, vw), rest(X.Fixed.g(z), cs, wd)))), (Fs.memory(w, w3, Tn.like.sizes(w, w3, b2), mem), (c, e))))), x)))))))})

def shares(+two: Nat, +cs: Mm.Buffers, +cs2: Mm.Buffers, +w: Mm.Buffers, +e: Es.Same(two, cs, cs2), vw: S.View.of(cs2, 0n, two, w)) -> Fs.Shares(w, cs):
  +l = {K.p2.snd(So.Behind.same(two, cs, cs2), Tn.Like(cs, cs2), e) : Tn.Like(cs, cs2)}
  shares.to(w, cs2, cs, Fs.shares(cs, cs2, cs, l, ({==}, ({==}, {==}))), Fs.shares.view(two, w, cs2, vw))

# a Way from cs2 on
def begins(+z: X.Fixed, +b: Bool, +k: Nat, +o: B.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +vs: B.Vars(), +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +a: {Md.Load(cs) == Some{Me.St{vs, cs}} : Mst()}, +bl: X.Blanks(True{}, X.Fixed.g(z), cs), uses: @+n: Nat -> Ca.Uses(n, X.Fixed.g(z), X.Fixed.x(z), s), +co: B.Code.there(X.Fixed.g(z), X.Fixed.x(z), cs), +sz: Ov.Sized(z, cs), lw: Ov.Once(o, z, s, xs), +ws: B.Vars(), +y: S.Cpu, +cs2: Mm.Buffers, +i: U32, +n: Nat, +j: Nat, +keep: Bool, +lk: Gc.Le(j, k), +l: {Tn.Loop(m, vs, cs) == Tn.Loop(n, ws, cs2) : Mst()}, +rn: B.Runs(ws, N.Prog.two(X.Fixed.g(z)), y, i), +le: Gc.Le(1n+U32.to_nat(i), n), +e: Es.Same(N.Prog.two(X.Fixed.g(z)), cs, cs2), +st: S.Control.is(cs2, 0, 0),
  +five: S.Control.is(cs2, 5, 0), +c: B.Count.zero(cs2), +sl: So.Sliced(N.Prog.two(X.Fixed.g(z)), cs2), +mem: B.Memory(cs2), wy: So.Way(j, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, keep, o, xs, y, Fi.Slice(cs2, 0n, N.Prog.two(X.Fixed.g(z))))) -> Ov.Out(z, b, k, o, s, xs, m, cs):
  +two = N.Prog.two(X.Fixed.g(z))
  +wd = {wide(X.Fixed.g(z), cs, cs2, fw, e, bl, sl) : Ov.Wide(two, cs)}
  +w = Fi.Slice(cs2, 0n, two)
  +vw = {Ze.view(cs2, two, fine(two, cs2, fw, sl)) : S.View.of(cs2, 0n, two, w)}
  +sh = Mo.shared(two, w, cs2, vw)
  after(z, b, k, o, s, xs, m, cs, vs, fw, a, bl, uses, co, sz, lw, wd, ws, cs2, w, n, j, lk, l, Mo.tail(two, cs, cs2, fw, e), blank(X.Fixed.g(z), cs, cs2, fw, e, wd, sl), Mo.memory(w, cs2, sh, mem), shares(two, cs, cs2, w, e, vw),
    Tn.turns(j, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, o, xs, n, i, ws, y, w, cs2, keep, fw, le, rn, vw, Mo.word(two, w, cs2, 0n, 0, vw, {==}, st), Mo.five(two, w, cs2, vw, five), Mo.count(two, w, cs2, vw, sh, c), wy))

# The dispatch ends before the first call, without the slices
# -----------------------------------------------------------

def words(+two: Nat, +n: U32, +cs: Mm.Buffers, +cs2: Mm.Buffers, +s: {W.Size(cs, 0) == Some{n} : MU()}, h: So.Behind.same(two, cs, cs2)) -> S.Words.both(Nat.sub(U32.to_nat(n), Sl.Slice.links(two)), cs, 0, Sl.Slice.links(two), cs2, 0, Sl.Slice.links(two)):
  (+m, (r, x)) = h
  (%K.some.inj(U32, m, n, Equal.trans(MU(), Some{m}, W.Size(cs, 0), Some{n}, Equal.sym(MU(), W.Size(cs, 0), Some{m}, r), s)) : S.Words.both(Nat.sub(U32.to_nat(_), Sl.Slice.links(two)), cs, 0, Sl.Slice.links(two), cs2, 0, Sl.Slice.links(two)); x)

def blanks(+g: N.Prog, +y: S.Cpu, +cs: Mm.Buffers, +cs2: Mm.Buffers, +g5: Fs.Wrote5(y, cs2), +e: {W.Size(Fs.Saves(y, cs2), 0) == W.Size(cs, 0) : MU()}, +b: So.Behind.same(N.Prog.two(g), cs, cs2), h: X.Blanks(True{}, g, cs)) -> X.Blanks(True{}, g, Fs.Saves(y, cs2)):
  (+n, (+s, (l, z))) = h
  +two = N.Prog.two(g)
  +k = U32.to_nat(n)
  (n, (Equal.trans(MU(), W.Size(Fs.Saves(y, cs2), 0), W.Size(cs, 0), Some{n}, e, s), (l, Mo.blank.saves(k, k, Sl.Slice.links(two), y, cs2, K.le.refl(k), Na.to.fits(n), {==}, g5, Mo.blank.move(k, k, Sl.Slice.links(two), cs, cs2, K.le.refl(k), words(two, n, cs, cs2, s, b), z)))))

def blanks.if(start: Bool, +g: N.Prog, +y: S.Cpu, +cs: Mm.Buffers, +cs2: Mm.Buffers, +g5: Fs.Wrote5(y, cs2), +e: {W.Size(Fs.Saves(y, cs2), 0) == W.Size(cs, 0) : MU()}, +b: So.Behind.same(N.Prog.two(g), cs, cs2), h: X.Blanks(start, g, cs)) -> X.Blanks(start, g, Fs.Saves(y, cs2)):
  match start h:
    case True{} x:
      blanks(g, y, cs, cs2, g5, e, b, x)
    case False{} x:
      Ov.blanks(g, False{}, cs, Fs.Saves(y, cs2), e, x)

def stays(+z: X.Fixed, +b: Bool, +k: Nat, +o: B.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +vs: B.Vars(), +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +a: {Md.Load(cs) == Some{Me.St{vs, cs}} : Mst()}, +start: Bool, +bl: X.Blanks(start, X.Fixed.g(z), cs), +p: Nat, +ws: B.Vars(), +y: S.Cpu, +cs2: Mm.Buffers, +q: U32, +le: Gc.Le(2n+p, k), +l: {Tn.Loop(m, vs, cs) == Some{Me.St{ws, cs2}} : Mst()}, +cpu: S.Vars.cpu(ws, y), +st: S.Control.is(cs2, 0, q),
  +e: Es.Same(N.Prog.two(X.Fixed.g(z)), cs, cs2), +c: So.Early.count(cs2), +five: S.Control.is(cs2, 5, 0), +bf: {b == False{} : Bool}, +wi: S.Control.is(cs2, G.Wait.wide(), 0), +pl: S.Placed(y), +g5: Fs.Wrote5(y, cs2),
  f: @+u: Mm.Buffers -> So.Near(Tn.Asked(q), N.Prog.two(X.Fixed.g(z)), cs2, u) -> So.Early.at(keep2 => o2 => ys => y2 => w => So.Early(p, start, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, keep2, o2, ys, y2, w), X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, xs, y, u, B.Status(u), o)) -> Ov.Out(z, b, k, o, s, xs, m, cs):
  +two = N.Prog.two(X.Fixed.g(z))
  +r = {Ov.saved.run(m, cs, ws, y, cs2, Equal.trans(Mst(), Fs.Works(m, cs), Tn.Loop(m, vs, cs), Some{Me.St{ws, cs2}}, Fs.works(m, cs, vs, a), l), cpu, g5) : {Fs.Run(m, cs) == Some{Me.St{ws, Fs.Saves(y, cs2)}} : Mst()}}
  Ov.ahead(z, b, k, o, s, xs, m, cs, Ov.stays(z, b, k, o, s, xs, m, cs, fw, start, p, ws, y, cs2, q, le, r, st, c, five, bf, wi, pl, g5, blanks.if(start, X.Fixed.g(z), y, cs, cs2, g5, Ov.sizes(m, cs, ws, Fs.Saves(y, cs2), r), K.p2.fst(So.Behind.same(two, cs, cs2), Tn.Like(cs, cs2), e), bl), f))

def halted.of(+z: X.Fixed, +b: Bool, +k: Nat, +o: B.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +vs: B.Vars(), +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +a: {Md.Load(cs) == Some{Me.St{vs, cs}} : Mst()}, +start: Bool, +bl: X.Blanks(start, X.Fixed.g(z), cs), uses: @+n: Nat -> Ca.Uses(n, X.Fixed.g(z), X.Fixed.x(z), s), +co: B.Code.there(X.Fixed.g(z), X.Fixed.x(z), cs), +sz: Ov.Sized(z, cs), lw: Ov.Once(o, z, s, xs), j: Nat, +ws: B.Vars(), +y: S.Cpu, +cs2: Mm.Buffers, +q: U32, +le: Gc.Le(1n+j, k), +l: {Tn.Loop(m, vs, cs) == Some{Me.St{ws, cs2}} : Mst()}, +cpu: S.Vars.cpu(ws, y), +st: S.Control.is(cs2, 0, q),
  +e: Es.Same(N.Prog.two(X.Fixed.g(z)), cs, cs2), +c: So.Early.count(cs2), +five: S.Control.is(cs2, 5, 0), +bf: {b == False{} : Bool}, x: So.Early(j, start, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, Tn.Asked(q), o, xs, y, cs2)) -> Ov.Out(z, b, k, o, s, xs, m, cs):
  match j le x:
    case 0n _ no:
      Bh.never(Ov.Out(z, b, k, o, s, xs, m, cs), no)
    case 1n++p +le Inl{h}:
      halted.if(start, z, b, k, o, s, xs, m, cs, vs, fw, a, uses, co, sz, lw, 1n+p, ws, y, cs2, q, le, l, cpu, st, e, five, bl, h)
    case 1n++p +le Inr{Tuple{Tuple{wi, pl}, f}}:
      stays(z, b, k, o, s, xs, m, cs, vs, fw, a, start, bl, p, ws, y, cs2, q, le, l, cpu, st, e, c, five, bf, wi, pl, Fs.writes(y, cs2, Ov.big(X.Fixed.g(z), start, cs, cs2, Es.size(N.Prog.two(X.Fixed.g(z)), cs, cs2, e), bl)), f)

# The first call comes
# --------------------

def stood(+z: X.Fixed, +b: Bool, +k: Nat, +o: B.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +start: Bool, +bl: X.Blanks(start, X.Fixed.g(z), cs), +cs2: Mm.Buffers, +has: {o == B.Says.has{} : B.Says}, +wi: S.Control.is(cs2, G.Wait.wide(), 0), +five: S.Control.is(cs2, 5, 0), +bf: {b == False{} : Bool}, h: Son.Stood(X.Fixed.g(z), X.Fixed.x(z), s, m, cs, cs2)) -> Ov.Out(z, b, k, o, s, xs, m, cs):
  (+ws, (+u, (+e, (+x, +q)))) = h
  (ws, (u, (e, Inr{Inl{(has, (Tw.halts(X.Fixed.g(z), X.Fixed.x(z), s, cs, u, x), (Son.five(cs2, u, q, five), Inr{((Son.wide.zero(cs2, u, q, wi), bf), Ov.blanks(X.Fixed.g(z), start, cs, u, Ov.sizes(m, cs, ws, u, e), bl))})))}})))

# the call is open at the end of the dispatch, or the turn ended
def comes(+z: X.Fixed, +b: Bool, +k: Nat, +o: B.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +start: Bool, +bl: X.Blanks(start, X.Fixed.g(z), cs), +sz: Ov.Sized(z, cs), lw: Ov.Ends.early(z, s, xs), +cs2: Mm.Buffers, +lk: {W.Size(cs2, 0) == W.Size(cs, 0) : MU()}, +has: {o == B.Says.has{} : B.Says}, +wi: S.Control.is(cs2, G.Wait.wide(), 0), +five: S.Control.is(cs2, 5, 0), +bf: {b == False{} : Bool}, h: Son.Lasts(X.Fixed.g(z), X.Fixed.x(z), s, m, cs, cs2)) -> Ov.Out(z, b, k, o, s, xs, m, cs):
  match h:
    case Inl{x}:
      stood(z, b, k, o, s, xs, m, cs, start, bl, cs2, has, wi, five, bf, x)
    case Inr{p}:
      Ov.past.early(z, b, k, o, s, xs, m, cs, cs2, fw, has, start, bl, bf, wi, five, lk, sz, lw, p)

def ends.early(+z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), h: Ov.Ends(z, s, xs)) -> Ov.Ends.early(z, s, xs):
  (_, e) = h
  e

def came(+z: X.Fixed, +b: Bool, +k: Nat, +o: B.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +vs: B.Vars(), +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +a: {Md.Load(cs) == Some{Me.St{vs, cs}} : Mst()}, +start: Bool, +bl: X.Blanks(start, X.Fixed.g(z), cs), uses: @+n: Nat -> Ca.Uses(n, X.Fixed.g(z), X.Fixed.x(z), s), +co: B.Code.there(X.Fixed.g(z), X.Fixed.x(z), cs), +sz: Ov.Sized(z, cs), lw: Ov.Once(o, z, s, xs), +ws: B.Vars(), +y: S.Cpu, +cs2: Mm.Buffers, +i: U32, +n: Nat, +l: {Tn.Loop(m, vs, cs) == Tn.Loop(n, ws, cs2) : Mst()}, +rn: B.Runs(ws, N.Prog.two(X.Fixed.g(z)), y, i), +le: Gc.Le(1n+U32.to_nat(i), n), +e: Es.Same(N.Prog.two(X.Fixed.g(z)), cs, cs2), +has: {o == B.Says.has{} : B.Says},
  +wi: S.Control.is(cs2, G.Wait.wide(), 0), +five: S.Control.is(cs2, 5, 0), +bf: {b == False{} : Bool}, h: So.Early.came(X.Fixed.g(z), X.Fixed.x(z), s, y, cs2)) -> Ov.Out(z, b, k, o, s, xs, m, cs):
  ((+ro, +mem), f) = h
  +two = N.Prog.two(X.Fixed.g(z))
  +w = Fi.Slice(cs2, 0n, two)
  +vw = {Mo.view(cs2, two, fw, ro) : S.View.of(cs2, 0n, two, w)}
  +sh = {shares(two, cs, cs2, w, e, vw) : Fs.Shares(w, cs)}
  comes(z, b, k, o, s, xs, m, cs, fw, start, bl, sz, ends.early(z, s, xs, lw(has)), cs2, Es.size(two, cs, cs2, e), has, wi, five, bf, Son.arrives(X.Fixed.g(z), X.Fixed.x(z), s, m, cs, ws, y, w, cs2, i, n, uses, fw, Equal.trans(Mst(), Fs.Works(m, cs), Tn.Loop(m, vs, cs), Tn.Loop(n, ws, cs2), Fs.works(m, cs, vs, a), l), rn, le, vw, Mo.tail(two, cs, cs2, fw, e), sh,
    Son.comes.home(X.Fixed.g(z), X.Fixed.x(z), s, y, w, fw, Son.home(X.Fixed.g(z), X.Fixed.x(z), w, cs2, cs, vw, co, sh, Mo.memory(w, cs2, Mo.shared(two, w, cs2, vw), mem), Tw.arrays(z, cs, sz)), Son.five(cs2, w, Son.viewed(two, w, cs2, vw), five), Son.came.zero(X.Fixed.g(z), X.Fixed.x(z), s, y, w, f(w)(vw)))))

# The loop
# --------

def begins.if(start: Bool, +z: X.Fixed, +b: Bool, +k: Nat, +o: B.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +vs: B.Vars(), +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +a: {Md.Load(cs) == Some{Me.St{vs, cs}} : Mst()}, uses: @+n: Nat -> Ca.Uses(n, X.Fixed.g(z), X.Fixed.x(z), s), +co: B.Code.there(X.Fixed.g(z), X.Fixed.x(z), cs), +sz: Ov.Sized(z, cs), lw: Ov.Once(o, z, s, xs), +ws: B.Vars(), +y: S.Cpu, +cs2: Mm.Buffers, +i: U32, +n: Nat, +j: Nat, +keep: Bool, +lk: Gc.Le(j, k), +l: {Tn.Loop(m, vs, cs) == Tn.Loop(n, ws, cs2) : Mst()}, +rn: B.Runs(ws, N.Prog.two(X.Fixed.g(z)), y, i), +le: Gc.Le(1n+U32.to_nat(i), n), +e: Es.Same(N.Prog.two(X.Fixed.g(z)), cs, cs2), +st: S.Control.is(cs2, 0, 0),
  +five: S.Control.is(cs2, 5, 0), +bl: X.Blanks(start, X.Fixed.g(z), cs), h: So.Begins.if(start, j, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, keep, o, xs, y, cs2)) -> Ov.Out(z, b, k, o, s, xs, m, cs):
  match start bl h:
    case True{} +bl Tuple{Tuple{Tuple{+c, +sl}, +mem}, f}:
      begins(z, b, k, o, s, xs, m, cs, vs, fw, a, bl, uses, co, sz, lw, ws, y, cs2, i, n, j, keep, lk, l, rn, le, e, st, five, c, sl, mem, f(Fi.Slice(cs2, 0n, N.Prog.two(X.Fixed.g(z))))(Ze.view(cs2, N.Prog.two(X.Fixed.g(z)), fine(N.Prog.two(X.Fixed.g(z)), cs2, fw, sl))))
    case False{} _ no:
      Bh.never(Ov.Out(z, b, k, o, s, xs, m, cs), no)

def goes(+z: X.Fixed, +b: Bool, +k: Nat, +o: B.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +vs: B.Vars(), +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +a: {Md.Load(cs) == Some{Me.St{vs, cs}} : Mst()}, +start: Bool, +bl: X.Blanks(start, X.Fixed.g(z), cs), uses: @+n: Nat -> Ca.Uses(n, X.Fixed.g(z), X.Fixed.x(z), s), +co: B.Code.there(X.Fixed.g(z), X.Fixed.x(z), cs), +sz: Ov.Sized(z, cs), lw: Ov.Once(o, z, s, xs), +bf: {b == False{} : Bool}, h: Es.After(k, start, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, o, xs, m, vs, cs)) -> Ov.Out(z, b, k, o, s, xs, m, cs):
  match h:
    case Inl{Tuple{+ws, Tuple{+y, Tuple{+cs2, Tuple{+q, Tuple{+j, Tuple{Tuple{+l, Tuple{+cpu, Tuple{+st, Tuple{+e, Tuple{+c, Tuple{+five, +le}}}}}}, x}}}}}}}:
      halted.of(z, b, k, o, s, xs, m, cs, vs, fw, a, start, bl, uses, co, sz, lw, j, ws, y, cs2, q, le, l, cpu, st, e, c, five, bf, x)
    case Inr{Inl{Tuple{+ws, Tuple{+y, Tuple{+cs2, Tuple{+i, Tuple{+n, Tuple{+j, Tuple{+keep, Tuple{Tuple{Tuple{+l, Tuple{Tuple{+rn, +le}, Tuple{+e, +st}}}, Tuple{+five, +lk}}, x}}}}}}}}}}:
      begins.if(start, z, b, k, o, s, xs, m, cs, vs, fw, a, uses, co, sz, lw, ws, y, cs2, i, n, j, keep, lk, l, rn, le, e, st, five, bl, x)
    case Inr{Inr{Tuple{+ws, Tuple{+y, Tuple{+cs2, Tuple{+i, Tuple{+n, Tuple{Tuple{Tuple{+l, Tuple{Tuple{+rn, +le}, Tuple{+e, _}}}, Tuple{_, Tuple{+has, Tuple{_, Tuple{+wi, +five}}}}}, x}}}}}}}}:
      came(z, b, k, o, s, xs, m, cs, vs, fw, a, start, bl, uses, co, sz, lw, ws, y, cs2, i, n, l, rn, le, e, has, wi, five, bf, x)

# The start
# ---------

def start(x: S.Cpu, +two: Nat, +n: U32, +cs: Mm.Buffers, h: S.Cpu.saved(x, cs), p: S.Placed(x), r2: S.Control.is(cs, 2, n), r4: {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : MU()}) -> {Md.Load(cs) == Some{Me.St{Fs.Vs(x, two, n), cs}} : Mst()}:
  match x h p:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{h1, Tuple{h2, Tuple{h3, Tuple{h4, h5}}}} q:
      Re.wakes(cs, n, pc, fp, alt, sp, Gr.U(two), acc, Fs.there(fp, q), r2, r4, h1, h2, h3, h4, h5)

def load(+x: S.Cpu, +two: Nat, +n: U32, +cs: Mm.Buffers, h: X.Wakes(True{}, x, two, cs), p: S.Placed(x), +r2: S.Control.is(cs, 2, n), r4: {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : MU()}) -> {Md.Load(cs) == Some{Me.St{Fs.Vs(x, two, n), cs}} : Mst()}:
  match h:
    case Inl{s}:
      start(x, two, n, cs, s, p, r2, r4)
    case Inr{Tuple{+i, Tuple{r, e}}}:
      (%K.some.inj(U32, i, n, Equal.trans(MU(), Some{i}, Me.Read(cs, 0, 2), Some{n}, Equal.sym(MU(), Me.Read(cs, 0, 2), Some{i}, r), r2)) : {Md.Load(cs) == Some{Me.St{Fs.Vs(x, two, _), cs}} : Mst()}; e)

def from.way(+z: X.Fixed, +b: Bool, +k: Nat, +o: B.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +n: U32, uses: @+n: Nat -> Ca.Uses(n, X.Fixed.g(z), X.Fixed.x(z), s), +co: B.Code.there(X.Fixed.g(z), X.Fixed.x(z), cs), +sz: Ov.Sized(z, cs), lw: Ov.Once(o, z, s, xs), +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +le: Gc.Le(1n+U32.to_nat(n), m), +r2: S.Control.is(cs, 2, n), r4: {Me.Read(cs, 3, 4) == Some{Gr.U(N.Prog.two(X.Fixed.g(z)))} : MU()}, +x: S.Cpu, +keep: Bool, +wk: X.Wakes(True{}, x, N.Prog.two(X.Fixed.g(z)), cs),
  +st: S.Control.is(cs, 0, 0), +five: S.Control.is(cs, 5, 0), +bl: X.Blanks(True{}, X.Fixed.g(z), cs), +c: B.Count.zero(cs), +sl: So.Sliced(N.Prog.two(X.Fixed.g(z)), cs), +mem: B.Memory(cs), h: S.Placed(x) & So.Way(k, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, keep, o, xs, x, Fi.Slice(cs, 0n, N.Prog.two(X.Fixed.g(z))))) -> Ov.Out(z, b, k, o, s, xs, m, cs):
  (p, wy) = h
  +two = N.Prog.two(X.Fixed.g(z))
  begins(z, b, k, o, s, xs, m, cs, Fs.Vs(x, two, n), fw, load(x, two, n, cs, wk, p, r2, r4), bl, uses, co, sz, lw, Fs.Vs(x, two, n), x, cs, n, m, k, keep, K.le.refl(k), {==}, Fs.runs(x, two, n), le, Es.same.refl(two, cs, Ov.has.size(X.Fixed.g(z), True{}, cs, bl)), st, five, c, sl, mem, wy)

def from.if(start: Bool, +z: X.Fixed, +b: Bool, +k: Nat, +o: B.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +n: U32, uses: @+n: Nat -> Ca.Uses(n, X.Fixed.g(z), X.Fixed.x(z), s), +co: B.Code.there(X.Fixed.g(z), X.Fixed.x(z), cs), +sz: Ov.Sized(z, cs), lw: Ov.Once(o, z, s, xs), +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +le: Gc.Le(1n+U32.to_nat(n), m), +r2: S.Control.is(cs, 2, n), r4: {Me.Read(cs, 3, 4) == Some{Gr.U(N.Prog.two(X.Fixed.g(z)))} : MU()}, +x: S.Cpu, +keep: Bool, +wk: X.Wakes(True{}, x, N.Prog.two(X.Fixed.g(z)), cs),
  +st: S.Control.is(cs, 0, 0), +five: S.Control.is(cs, 5, 0), +bl: X.Blanks(start, X.Fixed.g(z), cs), h: So.Begins.if(start, k, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, keep, o, xs, x, cs)) -> Ov.Out(z, b, k, o, s, xs, m, cs):
  match start bl h:
    case True{} +bl Tuple{Tuple{Tuple{+c, +sl}, +mem}, f}:
      +two = N.Prog.two(X.Fixed.g(z))
      from.way(z, b, k, o, s, xs, m, cs, n, uses, co, sz, lw, fw, le, r2, r4, x, keep, wk, st, five, bl, c, sl, mem, Fs.placed(k, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, keep, o, xs, x, Fi.Slice(cs, 0n, two), f(Fi.Slice(cs, 0n, two))(Ze.view(cs, two, fine(two, cs, fw, sl)))))
    case False{} _ no:
      Bh.never(Ov.Out(z, b, k, o, s, xs, m, cs), no)

def early.of(+z: X.Fixed, +b: Bool, +k: Nat, +o: B.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +n: U32, uses: @+n: Nat -> Ca.Uses(n, X.Fixed.g(z), X.Fixed.x(z), s), +co: B.Code.there(X.Fixed.g(z), X.Fixed.x(z), cs), +sz: Ov.Sized(z, cs), lw: Ov.Once(o, z, s, xs), +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +le: Gc.Le(1n+U32.to_nat(n), m), +r2: S.Control.is(cs, 2, n), r4: {Me.Read(cs, 3, 4) == Some{Gr.U(N.Prog.two(X.Fixed.g(z)))} : MU()}, +x0: S.Cpu, +keep: Bool, +bf: {b == False{} : Bool},
  +wk: X.Wakes(True{}, x0, N.Prog.two(X.Fixed.g(z)), cs), +st: S.Control.is(cs, 0, 0), +five: S.Control.is(cs, 5, 0), +ct: So.Early.count(cs), +start: Bool, +bl: X.Blanks(start, X.Fixed.g(z), cs), h: So.Early(k, start, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, keep, o, xs, x0, cs)) -> Ov.Out(z, b, k, o, s, xs, m, cs):
  match k h:
    case 0n no:
      Bh.never(Ov.Out(z, b, 0n, o, s, xs, m, cs), no)
    case 1n++p Inl{x}:
      from.if(start, z, b, 1n+p, o, s, xs, m, cs, n, uses, co, sz, lw, fw, le, r2, r4, x0, keep, wk, st, five, bl, x)
    case 1n++p Inr{Tuple{Tuple{+wi, +pl}, f}}:
      +two = N.Prog.two(X.Fixed.g(z))
      goes(z, b, 1n+p, o, s, xs, m, cs, Fs.Vs(x0, two, n), fw, load(x0, two, n, cs, wk, pl, r2, r4), start, bl, uses, co, sz, lw, bf, Es.turns(1n+p, start, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, o, xs, m, n, Fs.Vs(x0, two, n), x0, cs, keep, le, Fs.runs(x0, two, n), st, five, ct, Ov.has.size(X.Fixed.g(z), start, cs, bl), Inr{((wi, pl), f)}))

# LEMMA. n: the turns after the first one, as the host wrote them
def early(+z: X.Fixed, +b: Bool, +k: Nat, +o: B.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +n: U32, uses: @+n: Nat -> Ca.Uses(n, X.Fixed.g(z), X.Fixed.x(z), s), +co: B.Code.there(X.Fixed.g(z), X.Fixed.x(z), cs), +sz: Ov.Sized(z, cs), lw: Ov.Once(o, z, s, xs), +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +le: Gc.Le(1n+U32.to_nat(n), m), +r2: S.Control.is(cs, 2, n), r4: {Me.Read(cs, 3, 4) == Some{Gr.U(N.Prog.two(X.Fixed.g(z)))} : MU()},
  h: X.Ahead.early(True{}, b, k, X.Fixed.driver(z), o, X.Fixed.g(z), X.Fixed.x(z), s, xs, cs)) -> Ov.Out(z, b, k, o, s, xs, m, cs):
  (+x, (+keep, (+start, ((((_, bf), (wk, st)), (five, (ct, bl))), e)))) = h
  early.of(z, b, k, o, s, xs, m, cs, n, uses, co, sz, lw, fw, le, r2, r4, x, keep, bf, wk, st, five, ct, start, bl, e)
