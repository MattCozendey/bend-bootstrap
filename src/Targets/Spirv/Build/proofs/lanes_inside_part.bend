# A part of a turn
# ================
#
# The track says of the touches of a whole turn that the lane may do them. So it may do those of a part of it: of its head, which reads the instruction (LEMMA head). LEMMA code: such a part in the walk is one of the lane.
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/double.bend as Db
import ../../../../Shared/proofs/u32.bend as U32p
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_step.bend as Ts
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/stores_both.bend as Bo
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/may_memory.bend as Mo
import ../../Machine/proofs/may_loose.bend as Ls
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_block.bend as Bl
import ./lanes_host_starts.bend as Hs
import ./lanes_marked.bend as Ma
import ./kept_here.bend as Hk
import ./lanes_kept_rule.bend as Kr
import ./lanes_here_thin.bend as Ht
import ./lanes_known_on.bend as Ko
import ./lanes_own_rule.bend as Os
import ./lanes_own_zones.bend as Oz
import ./lanes_rest.bend as Re
import ./lanes_rest_ahead.bend as Ah
import ./lanes_saved.bend as Sa
import ./lanes_inside_slice.bend as Is
import ./lanes_inside_like.bend as Il
import ./lanes_inside_more.bend as Mr
import ./lanes_inside_owned.bend as Ow
import ./lanes_inside_touch.bend as To
import ./lanes_inside_save.bend as Sv
import ./lanes_apart.bend as Ap
import ./lanes_turn_reads.bend as Tr2
import ./lanes_control_zero.bend as Cz
import ./lanes_done_asks.bend as Da
import ./lanes_cap_stays.bend as Cs
import ./lanes_jump_rest.bend as Jr
import ./lanes_x2_lives.bend as Xl
import ./lanes_walk_turn.bend as Wt
import ./lanes_rest_view.bend as Rv
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/together_exp.bend as Xt
import ../../Machine/proofs/together_law.bend as Tl
import ../../Machine/proofs/together_marks.bend as Tm
import ../../Machine/proofs/touched_there.bend as Th
import ../../Machine/proofs/note_code.bend as Nc
import ./lanes_own_view.bend as O
import ./lanes_own_notes.bend as On
import ./lanes_walk_reads.bend as Wr
import ./lanes_inside_store.bend as Sr

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The touches of the first code
# -----------------------------

def join(xs: T.Touches(), +ys: T.Touches(), +ts: T.Touches(), a: Xt.Subs(xs, ts), b: Xt.Subs(ys, ts)) -> Xt.Subs(T.Both(xs, ys), ts):
  match xs a:
    case Nil{} _:
      b
    case Con{_, rest} Tuple{x, r}:
      (x, join(rest, ys, ts, r, b))

def next(m: Mu(), -f: U32 -> T.Touches(), -g: U32 -> T.Touches(), +ts: T.Touches(), h: Xt.Subs(T.Next(m, f), ts), z: @+x: U32 -> Xt.Subs(f(x), ts) -> Xt.Subs(g(x), ts)) -> Xt.Subs(T.Next(m, g), ts):
  match m h:
    case None{} _:
      Unit{}
    case Some{+x} h:
      z(x)(h)

def after(m: Mst(), -f: Vs() -> Mm.Buffers -> T.Touches(), -g: Vs() -> Mm.Buffers -> T.Touches(), +ts: T.Touches(), h: Xt.Subs(T.After(m, f), ts), z: @+ws: Vs() -> @+ds: Mm.Buffers -> Xt.Subs(f(ws)(ds), ts) -> Xt.Subs(g(ws)(ds), ts)) -> Xt.Subs(T.After(m, g), ts):
  match m h:
    case None{} _:
      Unit{}
    case Some{Me.St{+ws, +ds}} h:
      z(ws)(ds)(h)

# LEMMA
def first(c: Sh.Code, +q: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +ts: T.Touches(), +fl: Yes(To.Flat(c)), +h: Xt.Subs(T.Code.touches(Ks.Seq(c, q), n, k, i, vs, m), ts)) -> Xt.Subs(T.Code.touches(c, n, k, i, vs, m), ts):
  match c:
    case Sh.Code.end{}:
      Unit{}
    case Sh.Code.set{+v, +e, +d}:
      join(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m)), ts, Xt.subs.l(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(Ks.Seq(d, q), n, k, i, Me.With(U32, vs, v, 0, x), m)), ts, h),
        next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(Ks.Seq(d, q), n, k, i, Me.With(U32, vs, v, 0, x), m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m), ts, Xt.subs.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(Ks.Seq(d, q), n, k, i, Me.With(U32, vs, v, 0, x), m)), ts, h),
          +x => +h1 => first(d, q, n, k, i, Me.With(U32, vs, v, 0, x), m, ts, fl, h1)))
    case Sh.Code.if{+t, +a, +b, +d}:
      join(T.Exp.touches(t, n, vs, m), T.Next(Me.Exp.eval(t, n, vs, m), x => To.If.on(a, b, d, n, k, i, vs, m, x)), ts, Xt.subs.l(T.Exp.touches(t, n, vs, m), T.Next(Me.Exp.eval(t, n, vs, m), x => To.If.on(a, b, Ks.Seq(d, q), n, k, i, vs, m, x)), ts, h),
        next(Me.Exp.eval(t, n, vs, m), x => To.If.on(a, b, Ks.Seq(d, q), n, k, i, vs, m, x), x => To.If.on(a, b, d, n, k, i, vs, m, x), ts, Xt.subs.r(T.Exp.touches(t, n, vs, m), T.Next(Me.Exp.eval(t, n, vs, m), x => To.If.on(a, b, Ks.Seq(d, q), n, k, i, vs, m, x)), ts, h),
          +x => +h1 => join(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(To.Arm(a, b, n, k, i, vs, m, x), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), ts,
            Xt.subs.l(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(To.Arm(a, b, n, k, i, vs, m, x), ws => cs => T.Code.touches(Ks.Seq(d, q), n, k, i, ws, cs)), ts, h1),
            after(To.Arm(a, b, n, k, i, vs, m, x), ws => cs => T.Code.touches(Ks.Seq(d, q), n, k, i, ws, cs), ws => cs => T.Code.touches(d, n, k, i, ws, cs), ts,
              Xt.subs.r(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(To.Arm(a, b, n, k, i, vs, m, x), ws => cs => T.Code.touches(Ks.Seq(d, q), n, k, i, ws, cs)), ts, h1),
              +ws => +cs => +h2 => first(d, q, n, k, i, ws, cs, ts, fl, h2)))))
    case Sh.Code.put{+b, +at, +e, +d}:
      K.ff(Xt.Subs(T.Code.touches(Sh.Code.put{b, at, e, d}, n, k, i, vs, m), ts), fl)
    case Sh.Code.switch{+e, +cs, +d}:
      K.ff(Xt.Subs(T.Code.touches(Sh.Code.switch{e, cs, d}, n, k, i, vs, m), ts), fl)
    case Sh.Code.case{+a, +rest}:
      K.ff(Xt.Subs(T.Code.touches(Sh.Code.case{a, rest}, n, k, i, vs, m), ts), fl)

# LEMMA. The head of the turn
def head(+vs: Vs(), +m: Mm.Buffers) -> Xt.Subs(T.Code.touches(Ks.Turn.head(), 0, 0, 0, vs, m), T.Code.touches(Ma.Turn(), 0, 0, 0, vs, m)):
  first(Ks.Turn.head(), Ks.Turn.sw(), 0, 0, 0, vs, m, T.Code.touches(Ma.Turn(), 0, 0, 0, vs, m), {==}, Tl.subs.all(T.Code.touches(Ma.Turn(), 0, 0, 0, vs, m)))

# What holds of the parts
# -----------------------

def may(xs: T.Touches(), +ts: T.Touches(), +q: Ck.Rule, s: Xt.Subs(xs, ts), +h: Mo.Yes(Mo.Touches.may(q, ts))) -> Mo.Yes(Mo.Touches.may(q, xs)):
  match xs s:
    case Nil{} _:
      {==}
    case Con{+x, +rest} Tuple{a, r}:
      K.and.i(Mo.Touch.may(q, x), Mo.Touches.may(q, rest), Cs.may.in(ts, q, x, h, a), may(rest, ts, q, r, h))

def read.in(ts: T.Touches(), +two: Nat, +last: Bool, +t: T.Touch, +h: Yes(Wr.Reads.own(ts, two, last)), g: Ts.In(t, ts)) -> Yes(Wr.Touch.reads(t, two, last)):
  match ts g:
    case Nil{} z:
      Empty.absurd(Yes(Wr.Touch.reads(t, two, last)), z)
    case Con{+x, +rest} Inl{+e}:
      %Equal.sym(T.Touch, t, x, e) : Yes(Wr.Touch.reads(_, two, last))
      K.and.l(Wr.Touch.reads(x, two, last), Wr.Reads.own(rest, two, last), h)
    case Con{+x, +rest} Inr{z}:
      read.in(rest, two, last, t, K.and.r(Wr.Touch.reads(x, two, last), Wr.Reads.own(rest, two, last), h), z)

def reads(xs: T.Touches(), +ts: T.Touches(), +two: Nat, +last: Bool, s: Xt.Subs(xs, ts), +h: Yes(Wr.Reads.own(ts, two, last))) -> Yes(Wr.Reads.own(xs, two, last)):
  match xs s:
    case Nil{} _:
      {==}
    case Con{+x, +rest} Tuple{a, r}:
      K.and.i(Wr.Touch.reads(x, two, last), Wr.Reads.own(rest, two, last), read.in(ts, two, last, x, h, a), reads(rest, ts, two, last, r, h))

def free(xs: T.Touches(), +ts: T.Touches(), +b: U32, +i: U32, s: Xt.Subs(xs, ts), +h: Nc.Free(ts, b, i)) -> Nc.Free(xs, b, i):
  match xs s:
    case Nil{} _:
      Unit{}
    case Con{T.Touch{+w, +c, +j}, rest} Tuple{a, r}:
      (Nc.free.at(ts, w, c, j, b, i, h, a), free(rest, ts, b, i, r, h))

def frees(ps: O.Ps(), +xs: T.Touches(), +ts: T.Touches(), +s: Xt.Subs(xs, ts), h: O.Frees(ps, ts)) -> O.Frees(ps, xs):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Nc.Note{+b, +i, _}, rest} Tuple{+a, r}:
      (free(xs, ts, b, i, s, a), frees(rest, xs, ts, s, r))

def firsts.all(xs: T.Touches(), +ts: T.Touches(), s: Xt.Subs(xs, ts), +h: Ow.First.all(ts)) -> Ow.First.all(xs):
  match xs s:
    case Nil{} _:
      Unit{}
    case Con{+x, rest} Tuple{a, r}:
      (Sr.first.in(ts, x, h, a), firsts.all(rest, ts, r, h))

def firsts(l: Nat, +xs: T.Touches(), +ts: T.Touches(), s: Xt.Subs(xs, ts), +h: Ow.Firsts(l, ts)) -> Ow.Firsts(l, xs):
  match l h:
    case 0n _:
      Unit{}
    case 1n+_ +h:
      firsts.all(xs, ts, s, h)

# what the lane may do. q: the rule of its place, ns: the words that it noted
def Good(+q: Ck.Rule, +ns: O.Ps(), +l: Nat, +two: Nat, +last: Bool, +ts: T.Touches()) -> Data:
  Gc.And(Gc.And(Mo.Yes(Mo.Touches.may(q, ts)), Yes(Wr.Reads.own(ts, two, last))), Gc.And(O.Frees(ns, ts), Ow.Firsts(l, ts)))

# LEMMA
def good(+xs: T.Touches(), +ts: T.Touches(), +q: Ck.Rule, +ns: O.Ps(), +l: Nat, +two: Nat, +last: Bool, +s: Xt.Subs(xs, ts), h: Good(q, ns, l, two, last, ts)) -> Good(q, ns, l, two, last, xs):
  ((+a, +b), (c, +d)) = h
  ((may(xs, ts, q, s, a), reads(xs, ts, two, last, s, b)), (frees(ns, xs, ts, s, c), firsts(l, xs, ts, s, d)))

# LEMMA. Each of them is the lane's own
def owns(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +w: Mm.Buffers, +ts: T.Touches(), st: Sr.Stand(n9, g, x, l, cs, m, ks, s, p), h: Good(Kr.Rule(n9, x, p), On.Notes(ys, n, s), l, N.Prog.two(g), last, ts), +c: Yes(To.All.calm(Ow.Helps(l), ts)), +t: Th.All.there(ts, Tm.Sizes(w))) ->
  Wt.Touches.own(ts, l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), last, w):
  (((+big, +e), (+wh, (+pc, +four))), _) = st
  ((+a, +b), (f, +d)) = h
  +y = {N.Prog.layout(g) : Rt.Layout}
  (Wr.own(ts, l, y, ks, s, N.Prog.two(g), last, w, b, Jr.cells(x, n9, l, y, p, m, ks, s, N.Prog.two(g), w, ts, big, e, wh, pc, four, a, Ow.rest(l, ts, w, c, t, d))), f)

# LEMMA
def code(+c: Sh.Code, +n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +vs: Vs(), +t: Mm.Buffers, +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +w2: Mm.Buffers, +run: {Me.Code.run(c, 0, 0, 0, vs, w) == Some{Me.St{ws, w2}} : Mst()}, +z0: {W.Size(v, 0) == W.Size(w, 0) : Mu()}, st: Sr.Stand(n9, g, x, l, cs, m, ks, s, p), h: Good(Kr.Rule(n9, x, p), On.Notes(ys, n, s), l, N.Prog.two(g), last, T.Code.touches(c, 0, 0, 0, vs, w)),
  +ca: Yes(To.All.calm(Ow.Helps(l), T.Code.touches(c, 0, 0, 0, vs, w))), se: Wt.Sees(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), last, w, t, v)) -> Wt.After(c, l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), vs, t, v, ws, w, w2):
  Wt.code(c, l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), last, vs, t, v, ws, w, w2, run, z0, se, owns(n9, g, x, l, cs, m, ks, s, p, ys, n, last, w, T.Code.touches(c, 0, 0, 0, vs, w), st, h, ca, Th.code(c, 0, 0, 0, vs, w, Tm.Sizes(w), Me.St{ws, w2}, run, {==})))
