# The whole turn of the last jump
# ===============================
#
# LEMMA turn: G.Group.turn of ../../Machine/group.bend for the kind last, on what the lane sees (as ./lanes_pops_turn.bend for pops): the program returns to its bottom frame. It starts from J.Tracks in the memory of now, so it also
# goes behind the walk of the first lane down its stack. The lane has no entry: nothing waits below the last call. The turn writes the word of the mode, where off becomes none, and the value into the frame that goes on.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../../shared/word.bend as Wo
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_jumps.bend as J
import ./lanes_jumps_proof.bend as Jp
import ./lanes_steps.bend as T
import ./lanes_last_jump.bend as Lj
import ./lanes_turn_marked.bend as Tm
import ./lanes_control.bend as Co
import ./lanes_joins.bend as Jo
import ./lanes_pops.bend as Po
import ./lanes_turn_end.bend as Te
import ./lanes_given.bend as Gi
import ./lanes_bottom.bend as Bo
import ./lanes_goto.bend as Go
import ./lanes_last_run.bend as La
import ./lanes_pops_turn.bend as Pt

# A write of the mode
# -------------------

def fits.at(+two: Nat, +fs: Co.Fits(Sl.Slice.size(two))) -> Co.Fits(Nat.add(Sl.Slice.links(two), 49n)):
  N.fits.le(Nu.n32(), Nat.add(Sl.Slice.links(two), 49n), Sl.Slice.size(two), K.le.trans(Nat.add(Sl.Slice.links(two), 49n), 1n+Nat.add(Sl.Slice.links(two), 49n), Sl.Slice.size(two), K.le.right(1n, Nat.add(Sl.Slice.links(two), 49n)), Gi.high(two, 49n, {==})), fs)

# such writes are to control, behind the registers and the frames
def Mode.out(+cs: St.Stores()) -> Data:
  Gc.And(S.Yes(Co.None1(cs)), Co.Out(cs, 0n, 64n))

def not.one(+b: U32, +r: Bool, +e: {b == 0 : U32}, h: S.Yes(r)) -> S.Yes(Bool.and(Bool.not(U32.is_eq(1, b)), r)):
  %Equal.sym(U32, b, 0, e) : S.Yes(Bool.and(Bool.not(U32.is_eq(1, _)), r))
  h

def mode.con(+two: Nat, +b: U32, +i: U32, +x: U32, +rest: St.Stores(), +fs: Co.Fits(Sl.Slice.size(two)), h: Gc.Alt(Gc.And({b == 0 : U32}, J.Word.in([J.Link.word(two, G.At.mode())], i)), Gc.And({b == 1 : U32}, J.Word.in(Nil{}, i))), g: Mode.out(rest)) -> Mode.out(Con{St.Store{b, i, x}, rest}):
  match h g:
    case Inl{Tuple{+e, Inl{+q}}} Tuple{n, o}:
      (not.one(b, Co.None1(rest), e, n), ((Nat.add(Sl.Slice.links(two), 49n), (Equal.trans(U32, i, J.Link.word(two, G.At.mode()), Gr.U(Nat.add(Sl.Slice.links(two), 49n)), q, Co.link.at(two, 49n)), (fits.at(two, fs), Inr{{==}}))), o))
    case Inl{Tuple{_, Inr{n}}} _:
      Empty.absurd(Mode.out(Con{St.Store{b, i, x}, rest}), n)
    case Inr{Tuple{_, n}} _:
      Empty.absurd(Mode.out(Con{St.Store{b, i, x}, rest}), n)

def mode.out(cs: St.Stores(), +two: Nat, +fs: Co.Fits(Sl.Slice.size(two)), h: J.Stores.in(cs, [J.Link.word(two, G.At.mode())], Nil{})) -> Mode.out(cs):
  match cs h:
    case Nil{} _:
      ({==}, Unit{})
    case Con{St.Store{+b, +i, +x}, +rest} Tuple{a, r}:
      mode.con(two, b, i, x, rest, fs, a, mode.out(rest, two, fs, r))

# a lane with no entry
def Alone(+vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space) -> Data:
  J.Tracks(None{}, Nil{}, Nil{}, False{}, False{}, vs, v, n, ms, two, cs, s)

def alone.after(+vs: List<&2, U32>, +cs: St.Stores(), +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, c: S.Cells, +s: S.Space, +t: St.There(cs, v), o: Mode.out(cs), h: Alone(vs, v, n, ms, two, c, s)) -> Alone(vs, St.After(cs, v), n, ms, two, c, s):
  match c o h:
    case S.Cells{+m, _, _, _} Tuple{+no, +o1} Tuple{+k, Tuple{a, Tuple{b, Tuple{d, Tuple{e, Tuple{f, Tuple{sa, wo}}}}}}}:
      (k, (a, (b, (d, (e, (f, (Co.space(cs, v, n, s, t, o1, sa), Co.cells(m, v, St.After(cs, v), Co.same1(cs, v, t, no), n, ms, wo))))))))

def alone.mode(+vs: List<&2, U32>, +v: Mm.Buffers, +u: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +c: S.Cells, +s: S.Space, +fs: Co.Fits(Sl.Slice.size(two)), w: J.Writes(v, u, [J.Link.word(two, G.At.mode())], Nil{}), h: Alone(vs, v, n, ms, two, c, s)) -> Alone(vs, u, n, ms, two, c, s):
  match w:
    case Tuple{+cs, Tuple{+e, Tuple{+t, i}}}:
      %Equal.sym(Mm.Buffers, u, St.After(cs, v), e) : Alone(vs, _, n, ms, two, c, s)
      alone.after(vs, cs, v, n, ms, two, c, s, t, mode.out(cs, two, fs, i), h)

# The turn
# --------

# After the head: the return to the bottom frame, with a value for the frame yh. As Jo.Returns
def Returns(+xs: List<&2, U32>, +xl: U32, +xh: U32, +yh: U32, +q: U32, +k: U32) -> Data:
  Gc.And(Gc.And(S.Vars.has(xs, Ma.Code(), J.Goto()), Gc.And(S.Vars.has(xs, Ma.XL(), xl), Gc.And(S.Vars.has(xs, Ma.XHi(), xh), Gc.And(S.Vars.has(xs, Ma.YL(), G.Bottom.bytes()), S.Vars.has(xs, Ma.YHi(), yh))))),
    Gc.And(Gc.And(S.Vars.has(xs, G.Late.var(), q), Gc.And(S.Vars.has(xs, Ma.Left(), k), Gc.And(S.Vars.has(xs, Ma.Sp(), 1), S.Vars.has(xs, G.Fail(), 0)))),
      Gc.And({U32.is_eq(xh, 1920) == False{} : Bool}, Gc.And({J.Jump.is_frame(yh) == True{} : Bool}, Gc.And({J.Jump.learns(q, k) == False{} : Bool}, {U32.and(q, 1) == 0 : U32})))))

# what Jumps sets here
def Jump.vars() -> List<&2, U32>:
  List.append(&2, U32, [G.Taken(), G.Goes()], List.append(&2, U32, Bo.Bottom.vars(), List.append(&2, U32, Go.Goto.vars(), [G.Goes()])))

def All.vars() -> List<&2, U32>:
  List.append(&2, U32, Pt.Begin.vars(), List.append(&2, U32, Jump.vars(), Te.End.vars()))

def Written(+two: Nat, +alt: U32, +e: U32) -> List<&2, U32>:
  [J.Link.word(two, G.At.mode()), Te.Spot(alt, e), U32.add(Te.Spot(alt, e), 1)]

# the end of the turn. m: the mode before
def Ended(+vs: List<&2, U32>, +v: Mm.Buffers, +xl: U32, +m: U32, +e: U32, +alt: U32, +fp: U32, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space) -> Type:
  Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, w => J.Runs(G.Group.turn(), vs, v, ws, w) & Alone(ws, w, n, ms, two, cs, s) & J.Sets(vs, ws, All.vars()) & J.Writes(v, w, Written(two, alt, e), Nil{}) &
    Gc.And(Gc.And(S.Vars.has(ws, G.Mode(), Bo.Moved(m)), S.Link.is(w, two, G.At.mode(), Bo.Moved(m))), Gc.And(S.Vars.has(ws, Ma.Pc(), U32.add(xl, 1)), Gc.And(S.Vars.has(ws, Ma.Fp(), alt), S.Vars.has(ws, Ma.Alt(), fp))))>>

# what the lane knows without entries
def Free(+vs: List<&2, U32>, +two: Nat) -> Data:
  Gc.And(S.Vars.has(vs, G.On(), 1), Gc.And(S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), Gc.And(S.Vars.has(vs, G.Join(), 0), S.Vars.has(vs, G.Watch(), 4294967295))))

def free(+vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, c: S.Cells, +s: S.Space, h: Alone(vs, v, n, ms, two, c, s)) -> Free(vs, two):
  match c h:
    case S.Cells{_, _, _, _} Tuple{_, Tuple{Tuple{a, Tuple{b, Tuple{_, Tuple{_, j}}}}, Tuple{Tuple{w, _}, _}}}:
      (b, (a, (j, w)))

def or.zero(+g: U32, h: {U32.is_ne(g, 0) == True{} : Bool}) -> {U32.is_ne(U32.or(g, 0), 0) == True{} : Bool}:
  %Equal.sym(U32, U32.or(g, 0), g, Hf.u32.or.zero(g)) : {U32.is_ne(_, 0) == True{} : Bool}
  h

def links.out(+two: Nat, +cs: St.Stores(), h: Gi.Apart(cs, two)) -> Co.Out(cs, Sl.Slice.links(two), Sl.Slice.size(two)):
  match h:
    case Tuple{_, Tuple{_, o}}:
      o

# ws: after Before, u: its buffers, zs: after Jumps
def close(+vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +xl: U32, +yh: U32, +p: U32, +m: U32, +e: U32, +alt: U32, +fp: U32, +k: U32, +g: U32, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +w0: List<&2, U32>, +u: Mm.Buffers,
  +l: Pt.Long(vs), +head: J.Runs(Ks.Turn.head(), vs, v, xs, v), +jx: J.Sets(vs, xs, Pt.Head.vars()), +code: S.Vars.has(xs, Ma.Code(), J.Goto()), +hk: S.Vars.has(xs, Ma.Left(), k), +mark: Gt.Runs(G.Group.op(Ma.Op.goto_one{}), J.Goto(), J.Goto(), xs, v, Pt.On(xs, g), v), +again: S.Vars.has(vs, G.Again(), 0), +yes: {U32.is_ne(g, 0) == True{} : Bool}, +sl: Pt.Slot(v, two, alt, e), +tr: Alone(vs, v, n, ms, two, cs, s),
  +run: J.Runs(G.Jumps(), Pt.On(xs, g), v, Me.With(U32, Le.Puts(Go.Gs(xl, G.Bottom.bytes(), yh, e, alt, fp), w0), G.Goes(), 0, 0), u), +jb: J.Sets(Lj.Start(Pt.On(xs, g)), w0, Bo.Bottom.vars()), +wr: J.Writes(v, u, [J.Link.word(two, G.At.mode())], Nil{}), +hm: S.Vars.has(w0, G.Mode(), Bo.Moved(m)), +lm: S.Link.is(u, two, G.At.mode(), Bo.Moved(m))) ->
  Ended(vs, v, xl, m, e, alt, fp, n, ms, two, cs, s):
  match sl:
    case Tuple{+place, Tuple{+fz, Tuple{+i1, +i2}}}:
      +y0 = {Pt.On(xs, g) : List<&2, U32>}
      +y1 = {Lj.Start(y0) : List<&2, U32>}
      +gs = {Go.Gs(xl, G.Bottom.bytes(), yh, e, alt, fp) : Le.Sets()}
      +ps = {Le.Puts(gs, w0) : List<&2, U32>}
      +zs = {Me.With(U32, ps, G.Goes(), 0, 0) : List<&2, U32>}
      +rv = {T.room(vs, l) : Le.Room(vs)}
      +lx = {Jo.long.sets(vs, xs, Pt.Head.vars(), l, jx) : Pt.Long(xs)}
      +rx = {T.room(xs, lx) : Le.Room(xs)}
      +ly = {Jo.long.sets(xs, y0, [G.Goes()], lx, Pt.on(xs, g)) : Pt.Long(y0)}
      +ry = {T.room(y0, ly) : Le.Room(y0)}
      +l1 = {La.slen(y0, ly) : Pt.Long(y1)}
      +l0 = {Jo.long.sets(y1, w0, Bo.Bottom.vars(), l1, jb) : Pt.Long(w0)}
      +r0 = {T.room(w0, l0) : Le.Room(w0)}
      +jp = {(gs, ({==}, ({==}, {==}))) : J.Sets(w0, ps, Go.Goto.vars())}
      +lp = {Jo.long.sets(w0, ps, Go.Goto.vars(), l0, jp) : Pt.Long(ps)}
      +rp = {T.room(ps, lp) : Le.Room(ps)}
      +jg = {([Le.Known{G.Goes(), 0}], ({==}, ({==}, {==}))) : J.Sets(ps, zs, [G.Goes()])}
      +js = {([Le.Known{G.Goes(), 0}, Le.Known{G.Taken(), 0}], ({==}, ({==}, {==}))) : J.Sets(y0, y1, [G.Taken(), G.Goes()])}
      +jz = {T.sets.then(y0, y1, zs, [G.Taken(), G.Goes()], List.append(&2, U32, Bo.Bottom.vars(), List.append(&2, U32, Go.Goto.vars(), [G.Goes()])), js, T.sets.then(y1, w0, zs, Bo.Bottom.vars(), List.append(&2, U32, Go.Goto.vars(), [G.Goes()]), jb, T.sets.then(w0, ps, zs, Go.Goto.vars(), [G.Goes()], jp, jg))) : J.Sets(y0, zs, Jump.vars())}
      +lz = {Jo.long.sets(ps, zs, [G.Goes()], lp, jg) : Pt.Long(zs)}
      +rz = {T.room(zs, lz) : Le.Room(zs)}
      +nx = {U32.add(xl, 1) : U32}
      +more = {U32.is_ne(k, 0) : Bool}
      +hv = Jump.vars()
      +go = {[G.Goes()] : List<&2, U32>}
      +j1 = {Pt.in.after(v, u, [J.Link.word(two, G.At.mode())], Nil{}, Te.Spot(alt, e), wr, i1) : W.In(u, 0, Te.Spot(alt, e))}
      +j2 = {Pt.in.after(v, u, [J.Link.word(two, G.At.mode())], Nil{}, U32.add(Te.Spot(alt, e), 1), wr, i2) : W.In(u, 0, U32.add(Te.Spot(alt, e), 1))}
      +hfp = {T.sets.stay(ps, zs, go, Ma.Fp(), alt, rp, {==}, jg, Le.knows(gs, w0, Ma.Fp(), alt, r0, {==}, {==})) : S.Vars.has(zs, Ma.Fp(), alt)}
      +hal = {T.sets.stay(ps, zs, go, Ma.Alt(), fp, rp, {==}, jg, Le.knows(gs, w0, Ma.Alt(), fp, r0, {==}, {==})) : S.Vars.has(zs, Ma.Alt(), fp)}
      +all = {(T.sets.stay(y0, zs, hv, Ma.Code(), J.Goto(), ry, {==}, jz, T.sets.stay(xs, y0, go, Ma.Code(), J.Goto(), rx, {==}, Pt.on(xs, g), code)), (T.sets.stay(ps, zs, go, Ma.Many.var(), 1, rp, {==}, jg, Le.knows(gs, w0, Ma.Many.var(), 1, r0, {==}, {==})), (T.sets.stay(ps, zs, go, Ma.Next(), nx, rp, {==}, jg, Le.knows(gs, w0, Ma.Next(), nx, r0, {==}, {==})),
        (T.sets.stay(y0, zs, hv, Ma.Left(), k, ry, {==}, jz, T.sets.stay(xs, y0, go, Ma.Left(), k, rx, {==}, Pt.on(xs, g), hk)), (T.sets.stay(ps, zs, go, Ma.To(), alt, rp, {==}, jg, Le.knows(gs, w0, Ma.To(), alt, r0, {==}, {==})), (T.sets.stay(ps, zs, go, Ma.PD(), e, rp, {==}, jg, Le.knows(gs, w0, Ma.PD(), e, r0, {==}, {==})),
          (T.sets.stay(ps, zs, go, Ma.RL(), G.Bottom.bytes(), rp, {==}, jg, Le.knows(gs, w0, Ma.RL(), G.Bottom.bytes(), r0, {==}, {==})), (T.sets.stay(ps, zs, go, Ma.RH(), yh, rp, {==}, jg, Le.knows(gs, w0, Ma.RH(), yh, r0, {==}, {==})), Unit{})))))))) : Le.Has.all(Te.Us(nx, k, alt, e, G.Bottom.bytes(), yh), zs)}
      +ws = {Le.Puts(Te.New(more, nx, k, alt, e), zs) : List<&2, U32>}
      +fs = {Te.Given(alt, e, G.Bottom.bytes(), yh) : St.Stores()}
      +je = {Te.sets(more, zs, nx, k, alt, e) : J.Sets(zs, ws, Te.End.vars())}
      +jy = {T.sets.then(vs, xs, y0, Pt.Head.vars(), go, jx, Pt.on(xs, g)) : J.Sets(vs, y0, Pt.Begin.vars())}
      +ja = {T.sets.then(vs, y0, ws, Pt.Begin.vars(), List.append(&2, U32, Jump.vars(), Te.End.vars()), jy, T.sets.then(y0, zs, ws, Jump.vars(), Te.End.vars(), jz, je)) : J.Sets(vs, ws, All.vars())}
      +hc = {R.bin(Sh.Bin.and{}, Ma.V(Ma.Code()), Ma.K(127), xs, v, J.Goto(), 127, J.Goto(), code, {==}, {==}) : R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), xs, v, J.Goto())}
      +hg = {Le.knows([Le.Known{G.Goes(), g}], xs, G.Goes(), g, rx, {==}, {==}) : S.Vars.has(y0, G.Goes(), g)}
      +ay = {T.sets.stay(vs, y0, Pt.Begin.vars(), G.Again(), 0, rv, {==}, jy, again) : S.Vars.has(y0, G.Again(), 0)}
      +ap = {Pt.apart(v, two, alt, e, G.Bottom.bytes(), yh, (place, (fz, (i1, i2)))) : Gi.Apart(Te.Given(alt, e, G.Bottom.bytes(), yh), two)}
      (ws, (St.After(fs, u), (Tm.turn(vs, v, xs, v, g, 0, zs, u, ws, St.After(fs, u), head, hc, mark, hg, ay, yes, or.zero(g, yes), run, T.sets.stay(y0, zs, hv, G.Again(), 0, ry, {==}, jz, ay), Te.ends(more, zs, u, nx, k, alt, e, G.Bottom.bytes(), yh, rz, all, j1, j2, {==})),
        (Gi.tracks(None{}, Nil{}, Nil{}, False{}, False{}, ws, fs, u, n, ms, two, cs, s, (j2, (j1, Unit{})), fz, {==}, ap, alone.mode(ws, v, u, n, ms, two, cs, s, fz, wr, Jo.tracks(None{}, Nil{}, Nil{}, False{}, False{}, vs, ws, All.vars(), v, n, ms, two, cs, s, rv, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))), ja, tr))),
          (ja, (T.writes.then(v, u, St.After(fs, u), [J.Link.word(two, G.At.mode())], Nil{}, [Te.Spot(alt, e), U32.add(Te.Spot(alt, e), 1)], Nil{}, wr, Pt.given.writes(u, alt, e, G.Bottom.bytes(), yh, j1, j2)),
            ((T.sets.stay(zs, ws, Te.End.vars(), G.Mode(), Bo.Moved(m), rz, {==}, je, T.sets.stay(ps, zs, go, G.Mode(), Bo.Moved(m), rp, {==}, jg, T.sets.stay(w0, ps, Go.Goto.vars(), G.Mode(), Bo.Moved(m), r0, {==}, jp, hm))),
                Gi.one(fs, u, two, 49n, Bo.Moved(m), (j2, (j1, Unit{})), links.out(two, fs, ap), fz, {==}, lm)),
              (Pt.placed(more, zs, nx, k, alt, e, rz), (T.sets.stay(zs, ws, Te.End.vars(), Ma.Fp(), alt, rz, {==}, je, hfp), T.sets.stay(zs, ws, Te.End.vars(), Ma.Alt(), fp, rz, {==}, je, hal))))))))))

def of.ended(+vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +xl: U32, +xh: U32, +yh: U32, +p: U32, +m: U32, +q: U32, +e: U32, +alt: U32, +fp: U32, +k: U32, +g: U32, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space,
  +l: Pt.Long(vs), +head: J.Runs(Ks.Turn.head(), vs, v, xs, v), +jx: J.Sets(vs, xs, Pt.Head.vars()), +code: S.Vars.has(xs, Ma.Code(), J.Goto()), +hk: S.Vars.has(xs, Ma.Left(), k), +mark: Gt.Runs(G.Group.op(Ma.Op.goto_one{}), J.Goto(), J.Goto(), xs, v, Pt.On(xs, g), v), +again: S.Vars.has(vs, G.Again(), 0), +yes: {U32.is_ne(g, 0) == True{} : Bool}, +sl: Pt.Slot(v, two, alt, e), +tr: Alone(vs, v, n, ms, two, cs, s),
  h: La.Ended(Pt.On(xs, g), v, two, xl, xh, yh, m, 4294967295, q, k, p, e, alt, fp)) -> Ended(vs, v, xl, m, e, alt, fp, n, ms, two, cs, s):
  (+w0, h1) = h
  (+u, h2) = h1
  (run, h3) = h2
  (jb, h4) = h3
  (wr, h5) = h4
  (hm, lm) = h5
  close(vs, v, xs, xl, yh, p, m, e, alt, fp, k, g, n, ms, two, cs, s, w0, u, l, head, jx, code, hk, mark, again, yes, sl, tr, run, jb, wr, hm, lm)

# the operation in the switch only leaves its mark
def mark(+xs: List<&2, U32>, +v: Mm.Buffers, +g: U32, +yh: U32, +rx: Le.Room(xs), +hm: R.Is(Pt.Mark(), xs, v, g), +gn: {U32.is_eq(g, 0) == False{} : Bool}, +a5: S.Vars.has(xs, Ma.YHi(), yh)) -> Gt.Runs(G.Group.op(Ma.Op.goto_one{}), J.Goto(), J.Goto(), xs, v, Pt.On(xs, g), v):
  +also = {Ma.Join(Ma.Eq(Ma.XH(), G.K(1920)), Ma.Join(Ma.Eq(Ma.Y(), G.V(G.Watch())), Ma.Eq(Ma.Y(), G.K(G.Bottom.bytes())))) : Sh.Exp}
  Tm.marked(Ma.Op.goto_one{}, Ma.Y(), Ma.YH(), also, J.Goto(), J.Goto(), xs, v, g, Me.Bit(J.Jump.is_frame(yh)), Le.there(xs, G.Goes(), rx, {==}), hm, Pt.frame(Pt.On(xs, g), v, yh, T.sets.stay(xs, Pt.On(xs, g), [G.Goes()], Ma.YHi(), yh, rx, {==}, Pt.on(xs, g), a5)), gn)

def known(+vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +xl: U32, +xh: U32, +yh: U32, +p: U32, +m: U32, +q: U32, +e: U32, +alt: U32, +fp: U32, +k: U32, +g: U32, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space,
  +l: Pt.Long(vs), +tr: Alone(vs, v, n, ms, two, cs, s), +head: J.Runs(Ks.Turn.head(), vs, v, xs, v), +jx: J.Sets(vs, xs, Pt.Head.vars()), +mk: R.Is(Pt.Mark(), xs, v, g), +gn: {U32.is_eq(g, 0) == False{} : Bool}, +x1: S.Vars.has(xs, Ma.PD(), p), +x2: S.Vars.has(xs, Ma.PE(), e), +x3: S.Vars.has(xs, Ma.Alt(), alt), +x4: S.Vars.has(xs, Ma.Fp(), fp),
  +a1: S.Vars.has(xs, Ma.Code(), J.Goto()), +a2: S.Vars.has(xs, Ma.XL(), xl), +a3: S.Vars.has(xs, Ma.XHi(), xh), +a4: S.Vars.has(xs, Ma.YL(), G.Bottom.bytes()), +a5: S.Vars.has(xs, Ma.YHi(), yh), +b1: S.Vars.has(xs, G.Late.var(), q), +b2: S.Vars.has(xs, Ma.Left(), k), +b3: S.Vars.has(xs, Ma.Sp(), 1), +b4: S.Vars.has(xs, G.Fail(), 0),
  +c1: {U32.is_eq(xh, 1920) == False{} : Bool}, +c2: {J.Jump.is_frame(yh) == True{} : Bool}, +c3: {J.Jump.learns(q, k) == False{} : Bool}, +c4: {U32.and(q, 1) == 0 : U32}, +hm: S.Vars.has(vs, G.Mode(), m), +again: S.Vars.has(vs, G.Again(), 0), +th: La.There(v, two, xl, m, p), +sl: Pt.Slot(v, two, alt, e), quiet: La.Quiet(Pt.On(xs, g), v), f: Free(vs, two)) -> Ended(vs, v, xl, m, e, alt, fp, n, ms, two, cs, s):
  match f:
    case Tuple{+f1, Tuple{+f2, Tuple{+f3, +f4}}}:
      +y0 = {Pt.On(xs, g) : List<&2, U32>}
      +rv = {T.room(vs, l) : Le.Room(vs)}
      +lx = {Jo.long.sets(vs, xs, Pt.Head.vars(), l, jx) : Pt.Long(xs)}
      +rx = {T.room(xs, lx) : Le.Room(xs)}
      +o = {Pt.on(xs, g) : J.Sets(xs, y0, [G.Goes()])}
      +ly = {Jo.long.sets(xs, y0, [G.Goes()], lx, o) : Pt.Long(y0)}
      +jy = {T.sets.then(vs, xs, y0, Pt.Head.vars(), [G.Goes()], jx, o) : J.Sets(vs, y0, Pt.Begin.vars())}
      +b = Pt.Begin.vars()
      +go = {[G.Goes()] : List<&2, U32>}
      of.ended(vs, v, xs, xl, xh, yh, p, m, q, e, alt, fp, k, g, n, ms, two, cs, s, l, head, jx, a1, b2, mark(xs, v, g, yh, rx, mk, gn, a5), again, Pt.ne(g, gn), sl, tr,
        La.run(y0, v, two, xl, xh, yh, m, 4294967295, q, k, p, e, alt, fp, ly, (T.sets.stay(xs, y0, go, Ma.Code(), J.Goto(), rx, {==}, o, a1), (T.sets.stay(xs, y0, go, Ma.XL(), xl, rx, {==}, o, a2), (T.sets.stay(xs, y0, go, Ma.XHi(), xh, rx, {==}, o, a3), (T.sets.stay(xs, y0, go, Ma.YL(), G.Bottom.bytes(), rx, {==}, o, a4), (T.sets.stay(xs, y0, go, Ma.YHi(), yh, rx, {==}, o, a5),
          (T.sets.stay(vs, y0, b, G.On(), 1, rv, {==}, jy, f1), (T.sets.stay(vs, y0, b, G.Mode(), m, rv, {==}, jy, hm), (T.sets.stay(vs, y0, b, G.Rel(), Gr.U(Sl.Slice.links(two)), rv, {==}, jy, f2), (T.sets.stay(vs, y0, b, G.Join(), 0, rv, {==}, jy, f3), (T.sets.stay(vs, y0, b, G.Watch(), 4294967295, rv, {==}, jy, f4), (T.sets.stay(xs, y0, go, G.Late.var(), q, rx, {==}, o, b1),
            (T.sets.stay(xs, y0, go, Ma.Left(), k, rx, {==}, o, b2), (T.sets.stay(xs, y0, go, Ma.Sp(), 1, rx, {==}, o, b3), (T.sets.stay(xs, y0, go, G.Fail(), 0, rx, {==}, o, b4), (T.sets.stay(xs, y0, go, Ma.PD(), p, rx, {==}, o, x1), (T.sets.stay(xs, y0, go, Ma.PE(), e, rx, {==}, o, x2), (T.sets.stay(xs, y0, go, Ma.Alt(), alt, rx, {==}, o, x3), T.sets.stay(xs, y0, go, Ma.Fp(), fp, rx, {==}, o, x4)))))))))))))))))),
          th, (c1, (c2, ({==}, (c3, c4)))), quiet))

# LEMMA. xs: after the head. m: the mode, p: the words that the function xl takes. quiet: no lane is to stop, and none is to show its calls, after the operation
def turn(+vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +xl: U32, +xh: U32, +yh: U32, +p: U32, +m: U32, +q: U32, +e: U32, +alt: U32, +fp: U32, +k: U32, +g: U32, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space,
  +l: Pt.Long(vs), +tr: Alone(vs, v, n, ms, two, cs, s), hd: Pt.Reads(vs, v, xs, xl, p, e, alt, fp, g), re: Returns(xs, xl, xh, yh, q, k), +hm: S.Vars.has(vs, G.Mode(), m), +again: S.Vars.has(vs, G.Again(), 0), +th: La.There(v, two, xl, m, p), +sl: Pt.Slot(v, two, alt, e), quiet: La.Quiet(Pt.On(xs, g), v)) -> Ended(vs, v, xl, m, e, alt, fp, n, ms, two, cs, s):
  match hd re:
    case Tuple{Tuple{+head, +jx}, Tuple{Tuple{+mk, +gn}, Tuple{+rd, Tuple{+x1, Tuple{+x2, Tuple{+x3, +x4}}}}}} Tuple{Tuple{+a1, Tuple{+a2, Tuple{+a3, Tuple{+a4, +a5}}}}, Tuple{Tuple{+b1, Tuple{+b2, Tuple{+b3, +b4}}}, Tuple{+c1, Tuple{+c2, Tuple{+c3, +c4}}}}}:
      known(vs, v, xs, xl, xh, yh, p, m, q, e, alt, fp, k, g, n, ms, two, cs, s, l, tr, head, jx, mk, gn, x1, x2, x3, x4, a1, a2, a3, a4, a5, b1, b2, b3, b4, c1, c2, c3, c4, hm, again, th, sl, quiet, free(vs, v, n, ms, two, cs, s, tr))
