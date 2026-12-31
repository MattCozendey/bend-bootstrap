# The kind notes, up to the state behind the operation
# ====================================================
#
# The turn in the order in which the lane does it: the head, the operation with its mark, Before with Note (./lanes_notes_jump.bend), and the operation. LEMMA turn: so the pass goes on from the state Behind (./lanes_pass_behind.bend), and
# there the lane tracks its task as before; or it has noted the frame, and it tracks its task with one note more as soon as it has looked at its last frame again, which it does at the end of this pass.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/ks.bend as Ks
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_now.bend as Nw
import ./lanes_popped.bend as P
import ./lanes_joins.bend as Jo
import ./lanes_goto.bend as Go
import ./lanes_lane.bend as L
import ./lanes_kinds.bend as Kd
import ./lanes_on_view.bend as V
import ./lanes_frame.bend as Fr
import ./lanes_frame_first.bend as Ff
import ./lanes_last_jump.bend as Lj
import ./lanes_pops_turn.bend as Pt
import ./lanes_pass_behind.bend as Bh
import ./lanes_jump_steps.bend as Js
import ./lanes_jump_op.bend as Jr
import ./lanes_call_mark.bend as Cm
import ./lanes_notes_before.bend as Nb
import ./lanes_notes_held.bend as Nh
import ./lanes_notes_jump.bend as Nj
import ./lanes_notes_kind.bend as Nk

# What is given
# -------------

# the lane before its turn. q: the late value, k: the turns left, w: how many lanes there are
def Lane(+vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +q: U32, +k: U32) -> Data:
  Gc.And(Gc.And(Pt.Long(vs), V.Sees(vs, v, bs, start, size)), Gc.And(Gc.And(S.Vars.has(vs, G.Vars(), w), Gc.And(S.Vars.has(vs, G.Stage(), 0), Gc.And(S.Vars.has(vs, G.Fail(), 0), S.Vars.has(vs, G.Again(), 0)))),
    Gc.And(Gc.And(S.Vars.has(vs, G.Late.var(), q), S.Vars.has(vs, Ma.Left(), k)), Gc.And({J.Jump.learns(q, k) == False{} : Bool}, {U32.and(q, 1) == 0 : U32}))))

# what it has of its task and of its place
def Place(+lane: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space) -> Data:
  Gc.And(J.Tracks(own, es, ns, False{}, False{}, vs, v, n, ms, two, cs, s), Gc.And(J.Room(own, es, ns), Gc.And(J.Stands(lane, cs, s, v), Nw.Room.now(S.Cells.mem(cs), s, J.Count(own, es, ns)))))

# xs: after the head. The jump goes on under the frame f
def Under(+xs: List<&2, U32>, +n: Lr.Nums, +cs: S.Cells, +s: S.Space, +f: Fl.Frame, +fs: S.Frames()) -> Data:
  J.Frame.word(n, cs, s, f, fs, J.Jump.word(T.D(xs, Ma.Code()), T.D(xs, Ma.XL()), T.D(xs, Ma.YL())), J.Jump.word(T.D(xs, Ma.Code()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YHi())))

# Behind the operation
# --------------------

def Count(o: Bh.Jump) -> U32:
  match o:
    case Bh.Jump.two{}:
      2
    case _:
      1

# all that the turn sets, up to there
def Turn.vars() -> List<&2, U32>:
  List.append(&2, U32, Pt.Begin.vars(), List.append(&2, U32, Nj.Vars(), List.append(&2, U32, [G.Again()], Go.Goto.vars())))

# xs: after the head, ps: behind the operation
def Jumped(+o: Bh.Jump, +vs: List<&2, U32>, +xs: List<&2, U32>, +ps: List<&2, U32>) -> Data:
  Gc.And(J.Sets(vs, ps, Turn.vars()), Gc.And(Gc.And(S.Vars.has(ps, G.Taken(), 0), Gc.And(S.Vars.has(ps, G.Fail(), 0), Gc.And(S.Vars.has(ps, G.Goes(), U32.or(J.Bit(J.Jump.is_goto(T.D(xs, Ma.Code()))), U32.shrn(T.D(xs, Ma.Code()), 7n))), S.Vars.has(ps, G.KF(), Bool.pick(U32, J.Jump.is_goto(T.D(xs, Ma.Code())), T.D(xs, Ma.XL()), T.D(xs, Ma.PD())))))),
    Gc.And(Gc.And(S.Vars.has(ps, Ma.Many.var(), Count(o)), Gc.And(S.Vars.has(ps, Ma.To(), T.D(xs, Ma.Alt())), S.Vars.has(ps, Ma.PD(), T.D(xs, Ma.PE())))), Gc.And(S.Vars.has(ps, Ma.Next(), U32.add(T.D(xs, Ma.PD()), 1)), Gc.And(S.Vars.has(ps, Ma.Fp(), T.D(xs, Ma.Alt())), S.Vars.has(ps, Ma.Alt(), T.D(xs, Ma.Fp())))))))

# a: the lane has noted the frame
def Noted(a: Bool, +o: Bh.Jump, +nl: U32, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +xs: List<&2, U32>, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +f: Fl.Frame, +fs: S.Frames()) -> Type:
  match a:
    case False{}:
      Sigma<List<&2, U32>, ps => Js.Stepped(nl, Me.St{vs, bs}, ps, v, start, size) & Jumped(o, vs, xs, ps) & S.Vars.has(ps, G.Again(), 0) & J.Tracks(own, es, ns, False{}, False{}, ps, v, n, ms, two, cs, s)>
    case True{}:
      Sigma<List<&2, U32>, ps => Sigma<Mm.Buffers, u => Js.Stepped(nl, Me.St{vs, bs}, ps, u, start, size) & Jumped(o, vs, xs, ps) & S.Vars.has(ps, G.Again(), 1) & J.Writes(v, u, Nil{}, J.Note.words(s, J.Count(own, es, ns))) &
        @+js: List<&2, U32> -> P.Idle(js) -> @+qs: List<&2, U32> -> J.Sets(ps, qs, js) -> Nh.Topped(own, es, ns, qs, v, u, n, ms, two, cs, s, f, fs)>>

# The operation at the end
# ------------------------

# what the jump finds in the frames. ws: after Before
def Finds(+o: Bh.Jump, +ws: List<&2, U32>, +xs: List<&2, U32>) -> List<&2, U32>:
  Le.Puts(Jr.Out(o, T.D(xs, Ma.XL()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), T.D(xs, Ma.PD()), T.D(xs, Ma.PE()), T.D(xs, Ma.Alt()), T.D(xs, Ma.Fp())), ws)

def out(o: Bh.Jump, +ws: List<&2, U32>, +xs: List<&2, U32>, +r: Le.Room(ws), ca: Cm.Calls(o)) -> Gc.And(Gc.And(S.Vars.has(Finds(o, ws, xs), Ma.Many.var(), Count(o)), Gc.And(S.Vars.has(Finds(o, ws, xs), Ma.To(), T.D(xs, Ma.Alt())), S.Vars.has(Finds(o, ws, xs), Ma.PD(), T.D(xs, Ma.PE())))),
  Gc.And(S.Vars.has(Finds(o, ws, xs), Ma.Next(), U32.add(T.D(xs, Ma.PD()), 1)), Gc.And(S.Vars.has(Finds(o, ws, xs), Ma.Fp(), T.D(xs, Ma.Alt())), S.Vars.has(Finds(o, ws, xs), Ma.Alt(), T.D(xs, Ma.Fp()))))):
  match o ca:
    case Bh.Jump.one{} _:
      +us = {Jr.Js(1, T.D(xs, Ma.PD()), T.D(xs, Ma.PE()), T.D(xs, Ma.Alt()), T.D(xs, Ma.Fp())) : Le.Sets()}
      ((Le.knows(us, ws, Ma.Many.var(), 1, r, {==}, {==}), (Le.knows(us, ws, Ma.To(), T.D(xs, Ma.Alt()), r, {==}, {==}), Le.knows(us, ws, Ma.PD(), T.D(xs, Ma.PE()), r, {==}, {==}))),
        (Le.knows(us, ws, Ma.Next(), U32.add(T.D(xs, Ma.PD()), 1), r, {==}, {==}), (Le.knows(us, ws, Ma.Fp(), T.D(xs, Ma.Alt()), r, {==}, {==}), Le.knows(us, ws, Ma.Alt(), T.D(xs, Ma.Fp()), r, {==}, {==}))))
    case Bh.Jump.two{} _:
      +us = {Jr.Js(2, T.D(xs, Ma.PD()), T.D(xs, Ma.PE()), T.D(xs, Ma.Alt()), T.D(xs, Ma.Fp())) : Le.Sets()}
      ((Le.knows(us, ws, Ma.Many.var(), 2, r, {==}, {==}), (Le.knows(us, ws, Ma.To(), T.D(xs, Ma.Alt()), r, {==}, {==}), Le.knows(us, ws, Ma.PD(), T.D(xs, Ma.PE()), r, {==}, {==}))),
        (Le.knows(us, ws, Ma.Next(), U32.add(T.D(xs, Ma.PD()), 1), r, {==}, {==}), (Le.knows(us, ws, Ma.Fp(), T.D(xs, Ma.Alt()), r, {==}, {==}), Le.knows(us, ws, Ma.Alt(), T.D(xs, Ma.Fp()), r, {==}, {==}))))
    case Bh.Jump.goto{} no:
      Empty.absurd(Gc.And(Gc.And(S.Vars.has(Finds(Bh.Jump.goto{}, ws, xs), Ma.Many.var(), 1), Gc.And(S.Vars.has(Finds(Bh.Jump.goto{}, ws, xs), Ma.To(), T.D(xs, Ma.Alt())), S.Vars.has(Finds(Bh.Jump.goto{}, ws, xs), Ma.PD(), T.D(xs, Ma.PE())))),
        Gc.And(S.Vars.has(Finds(Bh.Jump.goto{}, ws, xs), Ma.Next(), U32.add(T.D(xs, Ma.PD()), 1)), Gc.And(S.Vars.has(Finds(Bh.Jump.goto{}, ws, xs), Ma.Fp(), T.D(xs, Ma.Alt())), S.Vars.has(Finds(Bh.Jump.goto{}, ws, xs), Ma.Alt(), T.D(xs, Ma.Fp()))))), no)

def reads(o: Bh.Jump, +v: Mm.Buffers, +xl: U32, +d: U32, ca: Cm.Calls(o)) -> Jr.Reads(o, v, xl, d):
  match o ca:
    case Bh.Jump.one{} _:
      Unit{}
    case Bh.Jump.two{} _:
      Unit{}
    case Bh.Jump.goto{} no:
      Empty.absurd({Me.Read(v, 3, xl) == Some{d} : Maybe<&2, U32>}, no)

# what the lane has with its mark g
def Begun(+o: Bh.Jump, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +g: U32) -> Data:
  Gc.And(Gc.And(Pt.Long(vs), Gc.And(J.Runs(Ks.Turn.head(), vs, v, xs, v), J.Sets(vs, xs, Pt.Head.vars()))), Gc.And(Gc.And(J.Runs(Bh.Op(o), xs, v, Pt.On(xs, g), v), {U32.is_ne(g, 0) == True{} : Bool}), Gc.And(Gc.And(Js.Codes(o, T.D(xs, Ma.Code())), S.Vars.has(xs, Ma.Sp(), 1)),
    Gc.And(S.Vars.has(vs, G.Stage(), 0), Gc.And(S.Vars.has(vs, G.Fail(), 0), S.Vars.has(vs, G.Again(), 0))))))

# from ws: after Before, with js
def Ended(+o: Bh.Jump, +nl: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +start: U32, +size: Nat, +xs: List<&2, U32>, +ws: List<&2, U32>, +u: Mm.Buffers, +a: U32) -> Data:
  Gc.And(Js.Stepped(nl, Me.St{vs, bs}, Finds(o, ws, xs), u, start, size), Gc.And(Jumped(o, vs, xs, Finds(o, ws, xs)), Gc.And(S.Vars.has(Finds(o, ws, xs), G.Again(), a), Gc.And(J.Sets(ws, Finds(o, ws, xs), Go.Goto.vars()), J.Sets(vs, Finds(o, ws, xs), Turn.vars())))))

def ended(+o: Bh.Jump, +nl: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +xs: List<&2, U32>, +g: U32, +ws: List<&2, U32>, +u: Mm.Buffers, +a: U32, +ca: Cm.Calls(o), +se: V.Sees(vs, v, bs, start, size), b: Begun(o, vs, v, xs, g), +run: J.Runs(G.Before(), Lj.Start(Pt.On(xs, g)), v, ws, u), +jw: J.Sets(Pt.On(xs, g), ws, List.append(&2, U32, Nj.Vars(), [G.Again()])),
  +ht: S.Vars.has(ws, G.Taken(), 0), +hg: S.Vars.has(ws, G.Goes(), U32.or(J.Bit(J.Jump.is_goto(T.D(xs, Ma.Code()))), U32.shrn(T.D(xs, Ma.Code()), 7n))), +hk: S.Vars.has(ws, G.KF(), Bool.pick(U32, J.Jump.is_goto(T.D(xs, Ma.Code())), T.D(xs, Ma.XL()), T.D(xs, Ma.PD()))), +ha: S.Vars.has(ws, G.Again(), a)) -> Ended(o, nl, vs, bs, start, size, xs, ws, u, a):
  match b:
    case Tuple{Tuple{+l, Tuple{+head, +jx}}, Tuple{Tuple{+mk, +gn}, Tuple{Tuple{+co, +sp}, Tuple{+st, Tuple{+fl, +ag}}}}}:
      +ys = {Pt.On(xs, g) : List<&2, U32>}
      +go = {[G.Goes()] : List<&2, U32>}
      +wv = List.append(&2, U32, Nj.Vars(), [G.Again()])
      +gv = Go.Goto.vars()
      +rv = {T.room(vs, l) : Le.Room(vs)}
      +lx = {Jo.long.sets(vs, xs, Pt.Head.vars(), l, jx) : Pt.Long(xs)}
      +rx = {T.room(xs, lx) : Le.Room(xs)}
      +oy = {Pt.on(xs, g) : J.Sets(xs, ys, go)}
      +ly = {Jo.long.sets(xs, ys, go, lx, oy) : Pt.Long(ys)}
      +ry = {T.room(ys, ly) : Le.Room(ys)}
      +lw = {Jo.long.sets(ys, ws, wv, ly, jw) : Pt.Long(ws)}
      +rw = {T.room(ws, lw) : Le.Room(ws)}
      +jy = {T.sets.then(vs, xs, ys, Pt.Head.vars(), go, jx, oy) : J.Sets(vs, ys, Pt.Begin.vars())}
      +xl = {T.D(xs, Ma.XL()) : U32}
      +yl = {T.D(xs, Ma.YL()) : U32}
      +yh = {T.D(xs, Ma.YHi()) : U32}
      +d = {T.D(xs, Ma.PD()) : U32}
      +e = {T.D(xs, Ma.PE()) : U32}
      +al = {T.D(xs, Ma.Alt()) : U32}
      +fp = {T.D(xs, Ma.Fp()) : U32}
      +c = {T.D(xs, Ma.Code()) : U32}
      +ps = {Finds(o, ws, xs) : List<&2, U32>}
      +js = {Jr.sets(o, ws, xl, yl, yh, d, e, al, fp) : J.Sets(ws, ps, gv)}
      +fw = {T.sets.stay(ys, ws, wv, G.Fail(), 0, ry, {==}, jw, T.sets.stay(vs, ys, Pt.Begin.vars(), G.Fail(), 0, rv, {==}, jy, fl)) : S.Vars.has(ws, G.Fail(), 0)}
      +op = {Jr.run(o, ws, xl, yl, yh, d, e, al, fp, u, lw, T.sets.stay(ys, ws, wv, Ma.XL(), xl, ry, {==}, jw, Cm.put(xs, g, Ma.XL(), xl, {==}, T.held(xs, Ma.XL(), rx, {==}))), T.sets.stay(ys, ws, wv, Ma.YL(), yl, ry, {==}, jw, Cm.put(xs, g, Ma.YL(), yl, {==}, T.held(xs, Ma.YL(), rx, {==}))),
        T.sets.stay(ys, ws, wv, Ma.YHi(), yh, ry, {==}, jw, Cm.put(xs, g, Ma.YHi(), yh, {==}, T.held(xs, Ma.YHi(), rx, {==}))), T.sets.stay(ys, ws, wv, Ma.PD(), d, ry, {==}, jw, Cm.put(xs, g, Ma.PD(), d, {==}, T.held(xs, Ma.PD(), rx, {==}))), T.sets.stay(ys, ws, wv, Ma.PE(), e, ry, {==}, jw, Cm.put(xs, g, Ma.PE(), e, {==}, T.held(xs, Ma.PE(), rx, {==}))),
        T.sets.stay(ys, ws, wv, Ma.Alt(), al, ry, {==}, jw, Cm.put(xs, g, Ma.Alt(), al, {==}, T.held(xs, Ma.Alt(), rx, {==}))), T.sets.stay(ys, ws, wv, Ma.Fp(), fp, ry, {==}, jw, Cm.put(xs, g, Ma.Fp(), fp, {==}, T.held(xs, Ma.Fp(), rx, {==}))), reads(o, u, xl, d, ca)) : J.Runs(Ma.Op.code(Bh.Jump.op(o)), ws, u, ps, u)}
      +sv = {T.sets.then(vs, ys, ps, Pt.Begin.vars(), List.append(&2, U32, wv, gv), jy, T.sets.then(ys, ws, ps, wv, gv, jw, js)) : J.Sets(vs, ps, Turn.vars())}
      +hc = {T.held(xs, Ma.Code(), rx, {==}) : S.Vars.has(xs, Ma.Code(), c)}
      (Js.steps(o, nl, vs, v, bs, xs, c, g, 0, ws, u, ps, start, size, lx, se, ((head, (mk, (run, op))), ((st, (hc, co)), ((gn, (Le.with.same(xs, G.Goes(), 0, g, Le.there(xs, G.Goes(), rx, {==})), (T.sets.stay(vs, ys, Pt.Begin.vars(), G.Again(), 0, rv, {==}, jy, ag), T.sets.stay(ys, Lj.Start(ys), Jo.Begun(), Ma.Sp(), 1, ry, {==}, Jo.start(ys), Cm.put(xs, g, Ma.Sp(), 1, {==}, sp))))),
          (ht, (fw, T.sets.stay(ys, ws, wv, Ma.Code(), c, ry, {==}, jw, Cm.put(xs, g, Ma.Code(), c, {==}, hc)))))))),
        ((sv, ((T.sets.stay(ws, ps, gv, G.Taken(), 0, rw, {==}, js, ht), (T.sets.stay(ws, ps, gv, G.Fail(), 0, rw, {==}, js, fw), (T.sets.stay(ws, ps, gv, G.Goes(), U32.or(J.Bit(J.Jump.is_goto(c)), U32.shrn(c, 7n)), rw, {==}, js, hg), T.sets.stay(ws, ps, gv, G.KF(), Bool.pick(U32, J.Jump.is_goto(c), xl, d), rw, {==}, js, hk)))), out(o, ws, xs, rw, ca))),
          (T.sets.stay(ws, ps, gv, G.Again(), a, rw, {==}, js, ha), (js, sv))))

# From Before to there
# --------------------

def same(+zs: List<&2, U32>, +js: List<&2, U32>) -> J.Sets(zs, zs, js):
  (Nil{}, ({==}, ({==}, {==})))

def again.one(+zs: List<&2, U32>) -> J.Sets(zs, Me.With(U32, zs, G.Again(), 0, 1), [G.Again()]):
  ([Le.Known{G.Again(), 1}], ({==}, ({==}, {==})))

def over(+zs: List<&2, U32>, +j: U32, +x: U32, +n: {U32.is_eq(G.Again(), j) == False{} : Bool}, +y: S.Vars.has(zs, j, x)) -> S.Vars.has(Me.With(U32, zs, G.Again(), 0, 1), j, x):
  Equal.trans(Maybe<&2, U32>, Me.At(U32, Me.With(U32, zs, G.Again(), 0, 1), j, 0), Me.At(U32, zs, j, 0), Some{x}, Le.with.other(zs, G.Again(), j, 0, 1, n), y)

def still.of(+o: Bh.Jump, +nl: U32, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +xs: List<&2, U32>, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +f: Fl.Frame, +fs: S.Frames(), +ws: List<&2, U32>, +r: Le.Room(ws),
  +tr: J.Tracks(own, es, ns, False{}, False{}, ws, v, n, ms, two, cs, s), e: Ended(o, nl, vs, bs, start, size, xs, ws, v, 0)) -> Noted(False{}, o, nl, own, es, ns, vs, v, bs, start, size, xs, n, ms, two, cs, s, f, fs):
  match e:
    case Tuple{+st, Tuple{+ju, Tuple{+ha, Tuple{+js, _}}}}:
      (Finds(o, ws, xs), (st, (ju, (ha, Jo.tracks(own, es, ns, False{}, False{}, ws, Finds(o, ws, xs), Go.Goto.vars(), v, n, ms, two, cs, s, r, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))), js, tr)))))

def note.of(+o: Bh.Jump, +nl: U32, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +xs: List<&2, U32>, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +f: Fl.Frame, +fs: S.Frames(), +zs: List<&2, U32>, +u: Mm.Buffers,
  +wr: J.Writes(v, u, Nil{}, J.Note.words(s, J.Count(own, es, ns))), next: @+js: List<&2, U32> -> P.Idle(js) -> @+qs: List<&2, U32> -> J.Sets(zs, qs, js) -> Nh.Topped(own, es, ns, qs, v, u, n, ms, two, cs, s, f, fs), e: Ended(o, nl, vs, bs, start, size, xs, Me.With(U32, zs, G.Again(), 0, 1), u, 1)) ->
  Noted(True{}, o, nl, own, es, ns, vs, v, bs, start, size, xs, n, ms, two, cs, s, f, fs):
  match e:
    case Tuple{+st, Tuple{+ju, Tuple{+ha, Tuple{+jo, _}}}}:
      +ws = {Me.With(U32, zs, G.Again(), 0, 1) : List<&2, U32>}
      +ps = {Finds(o, ws, xs) : List<&2, U32>}
      (ps, (u, (st, (ju, (ha, (wr, +js => id => +qs => hs => next(List.append(&2, U32, [G.Again()], List.append(&2, U32, Go.Goto.vars(), js)))(id)(qs)(T.sets.then(zs, ws, qs, [G.Again()], List.append(&2, U32, Go.Goto.vars(), js), again.one(zs), T.sets.then(ws, ps, qs, Go.Goto.vars(), js, jo, hs)))))))))

def went(a: Bool, +o: Bh.Jump, +nl: U32, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +xs: List<&2, U32>, +g: U32, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +f: Fl.Frame, +fs: S.Frames(), +ca: Cm.Calls(o), +se: V.Sees(vs, v, bs, start, size),
  +ly: Pt.Long(Pt.On(xs, g)), +ha: S.Vars.has(Pt.On(xs, g), G.Again(), 0), b: Begun(o, vs, v, xs, g), h: Nj.Went(a, own, es, ns, Pt.On(xs, g), v, n, ms, two, cs, s, f, fs, U32.or(J.Bit(J.Jump.is_goto(T.D(xs, Ma.Code()))), U32.shrn(T.D(xs, Ma.Code()), 7n)), Bool.pick(U32, J.Jump.is_goto(T.D(xs, Ma.Code())), T.D(xs, Ma.XL()), T.D(xs, Ma.PD())))) ->
  Noted(a, o, nl, own, es, ns, vs, v, bs, start, size, xs, n, ms, two, cs, s, f, fs):
  match a h:
    case False{} Tuple{+zs, Tuple{+run, Tuple{+j, Tuple{+ht, Tuple{+hg, Tuple{+hk, +tr}}}}}}:
      +ys = {Pt.On(xs, g) : List<&2, U32>}
      +ry = {T.room(ys, ly) : Le.Room(ys)}
      +jw = {T.sets.then(ys, zs, zs, Jo.Known(), [G.Ent(), G.U0(), G.Again()], j, same(zs, [G.Ent(), G.U0(), G.Again()])) : J.Sets(ys, zs, List.append(&2, U32, Nj.Vars(), [G.Again()]))}
      still.of(o, nl, own, es, ns, vs, v, bs, start, size, xs, n, ms, two, cs, s, f, fs, zs, T.room(zs, Jo.long.sets(ys, zs, Jo.Known(), ly, j)), tr,
        ended(o, nl, vs, v, bs, start, size, xs, g, zs, v, 0, ca, se, b, run, jw, ht, hg, hk, T.sets.stay(ys, zs, Jo.Known(), G.Again(), 0, ry, {==}, j, ha)))
    case True{} Tuple{+zs, Tuple{+u, Tuple{+run, Tuple{+j, Tuple{+ht, Tuple{+hg, Tuple{+hk, Tuple{_, Tuple{+wr, next}}}}}}}}}:
      +ys = {Pt.On(xs, g) : List<&2, U32>}
      +ws = {Me.With(U32, zs, G.Again(), 0, 1) : List<&2, U32>}
      +rz = {T.room(zs, Jo.long.sets(ys, zs, Nj.Vars(), ly, j)) : Le.Room(zs)}
      note.of(o, nl, own, es, ns, vs, v, bs, start, size, xs, n, ms, two, cs, s, f, fs, zs, u, wr, next,
        ended(o, nl, vs, v, bs, start, size, xs, g, ws, u, 1, ca, se, b, run, T.sets.then(ys, zs, ws, Nj.Vars(), [G.Again()], j, again.one(zs)), over(zs, G.Taken(), 0, {==}, ht), over(zs, G.Goes(), U32.or(J.Bit(J.Jump.is_goto(T.D(xs, Ma.Code()))), U32.shrn(T.D(xs, Ma.Code()), 7n)), {==}, hg),
          over(zs, G.KF(), Bool.pick(U32, J.Jump.is_goto(T.D(xs, Ma.Code())), T.D(xs, Ma.XL()), T.D(xs, Ma.PD())), {==}, hk), Le.with.same(zs, G.Again(), 0, 1, Le.there(zs, G.Again(), rz, {==}))))

# The turn
# --------

# what LEMMA turn gives
def Turned(+o: Bh.Jump, +nl: U32, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +xs: List<&2, U32>, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +f: Fl.Frame, +fs: S.Frames()) -> Type:
  Sigma<Bool, a => Noted(a, o, nl, own, es, ns, vs, v, bs, start, size, xs, n, ms, two, cs, s, f, fs)>

def result(+o: Bh.Jump, +nl: U32, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +xs: List<&2, U32>, +g: U32, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +f: Fl.Frame, +fs: S.Frames(), +ca: Cm.Calls(o), +se: V.Sees(vs, v, bs, start, size),
  +ly: Pt.Long(Pt.On(xs, g)), +ha: S.Vars.has(Pt.On(xs, g), G.Again(), 0), b: Begun(o, vs, v, xs, g), h: Sigma<Bool, a => Nj.Went(a, own, es, ns, Pt.On(xs, g), v, n, ms, two, cs, s, f, fs, U32.or(J.Bit(J.Jump.is_goto(T.D(xs, Ma.Code()))), U32.shrn(T.D(xs, Ma.Code()), 7n)), Bool.pick(U32, J.Jump.is_goto(T.D(xs, Ma.Code())), T.D(xs, Ma.XL()), T.D(xs, Ma.PD())))>) ->
  Turned(o, nl, own, es, ns, vs, v, bs, start, size, xs, n, ms, two, cs, s, f, fs):
  (+a, w) = h
  (a, went(a, o, nl, own, es, ns, vs, v, bs, start, size, xs, g, n, ms, two, cs, s, f, fs, ca, se, ly, ha, b, w))

def from.met(+o: Bh.Jump, +nl: U32, +lane: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +q: U32, +k: U32, +xs: List<&2, U32>, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +f: Fl.Frame, +fs: S.Frames(), +ca: Cm.Calls(o),
  la: Lane(vs, v, bs, start, size, w, q, k), pl: Place(lane, own, es, ns, vs, v, n, ms, two, cs, s), +head: J.Runs(Ks.Turn.head(), vs, v, xs, v), +jx: J.Sets(vs, xs, Pt.Head.vars()), +un: Under(xs, n, cs, s, f, fs), m: Nk.Met(o, v, xs, q, k)) -> Turned(o, nl, own, es, ns, vs, v, bs, start, size, xs, n, ms, two, cs, s, f, fs):
  match la pl m:
    case Tuple{Tuple{+l, +se}, Tuple{Tuple{_, Tuple{+st, Tuple{+fl, +ag}}}, Tuple{_, Tuple{_, +ev}}}} Tuple{+tr, Tuple{+rm, Tuple{+sd, +nu}}} Tuple{+g, Tuple{+g0, Tuple{Tuple{+mk, +gn}, Tuple{Tuple{+co, +sp}, +sa}}}}:
      +ys = {Pt.On(xs, g) : List<&2, U32>}
      +c = {T.D(xs, Ma.Code()) : U32}
      +rv = {T.room(vs, l) : Le.Room(vs)}
      +lx = {Jo.long.sets(vs, xs, Pt.Head.vars(), l, jx) : Pt.Long(xs)}
      +oy = {Pt.on(xs, g) : J.Sets(xs, ys, [G.Goes()])}
      +ly = {Jo.long.sets(xs, ys, [G.Goes()], lx, oy) : Pt.Long(ys)}
      +jy = {T.sets.then(vs, xs, ys, Pt.Head.vars(), [G.Goes()], jx, oy) : J.Sets(vs, ys, Pt.Begin.vars())}
      +ha = {T.sets.stay(vs, ys, Pt.Begin.vars(), G.Again(), 0, rv, {==}, jy, ag) : S.Vars.has(ys, G.Again(), 0)}
      result(o, nl, own, es, ns, vs, v, bs, start, size, xs, g, n, ms, two, cs, s, f, fs, ca, se, ly, ha, ((l, (head, jx)), ((mk, gn), ((co, sp), (st, (fl, ag))))),
        Nj.noted(lane, own, es, ns, ys, v, n, ms, two, cs, s, f, fs, c, T.D(xs, Ma.XL()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), T.D(xs, Ma.PD()), g0, q, k, ly, ev, ha, rm, sd,
          Jo.tracks(own, es, ns, False{}, False{}, vs, ys, Pt.Begin.vars(), v, n, ms, two, cs, s, rv, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))), jy, tr), nu, un, sa))

# the lane can read the frame
def frame.reads(+lane: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +f: Fl.Frame, +fs: S.Frames(), pl: Place(lane, own, es, ns, vs, v, n, ms, two, cs, s), +un: Under(xs, n, cs, s, f, fs)) -> Nk.Frame.reads(v, J.Jump.word(T.D(xs, Ma.Code()), T.D(xs, Ma.XL()), T.D(xs, Ma.YL()))):
  match pl:
    case Tuple{+tr, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{+p, Tuple{+fq, Tuple{+pg, _}}}}}, _}}}:
      +l = {J.Jump.word(T.D(xs, Ma.Code()), T.D(xs, Ma.XL()), T.D(xs, Ma.YL())) : U32}
      +h = {J.Jump.word(T.D(xs, Ma.Code()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YHi())) : U32}
      +ws = {P.words.of(own, es, ns, False{}, False{}, vs, v, n, ms, two, cs, s, tr) : Lw.Words(S.Cells.mem(cs), n, ms, v, 1, 0n)}
      (Ff.first(n, ms, cs, s, f, fs, l, h, v, p, fq, pg, un, ws), Fr.flags(n, ms, cs, s, f, fs, l, h, v, p, fq, pg, un, ws))

def met.of(+o: Bh.Jump, +nl: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +q: U32, +k: U32, +xs: List<&2, U32>, +ca: Cm.Calls(o), +l: Pt.Long(vs), +hw: S.Vars.has(vs, G.Vars(), w), +hq: S.Vars.has(vs, G.Late.var(), q), +hk: S.Vars.has(vs, Ma.Left(), k), +le: {J.Jump.learns(q, k) == False{} : Bool}, +jx: J.Sets(vs, xs, Pt.Head.vars()),
  fr: Nk.Frame.reads(v, J.Jump.word(T.D(xs, Ma.Code()), T.D(xs, Ma.XL()), T.D(xs, Ma.YL()))), +h: Nk.Part(o, nl, Kd.Fetched(nl, Me.St{vs, bs})), e: V.Ended(L.Fetch.code(), nl, vs, bs, xs, v, start, size)) -> Nk.Met(o, v, xs, q, k):
  (+b1, (+a, +s)) = e
  +r = {T.room(vs, l) : Le.Room(vs)}
  +hv = Pt.Head.vars()
  Nk.met(o, nl, v, xs, b1, start, size, w, q, k, Jo.long.sets(vs, xs, hv, l, jx), ca, T.sets.stay(vs, xs, hv, G.Vars(), w, r, {==}, jx, hw), T.sets.stay(vs, xs, hv, G.Late.var(), q, r, {==}, jx, hq), T.sets.stay(vs, xs, hv, Ma.Left(), k, r, {==}, jx, hk), le, s, fr,
    (%V.from(L.Fetch.code(), nl, Me.St{vs, bs}, Me.St{xs, b1}, Me.St{vs, bs}, a) : Nk.Part(o, nl, _); h))

def met(+o: Bh.Jump, +nl: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +q: U32, +k: U32, +xs: List<&2, U32>, +ca: Cm.Calls(o), la: Lane(vs, v, bs, start, size, w, q, k), +head: J.Runs(Ks.Turn.head(), vs, v, xs, v), +jx: J.Sets(vs, xs, Pt.Head.vars()), fr: Nk.Frame.reads(v, J.Jump.word(T.D(xs, Ma.Code()), T.D(xs, Ma.XL()), T.D(xs, Ma.YL()))),
  +h: Nk.Part(o, nl, Kd.Fetched(nl, Me.St{vs, bs}))) -> Nk.Met(o, v, xs, q, k):
  match la:
    case Tuple{Tuple{+l, +se}, Tuple{Tuple{+hw, _}, Tuple{Tuple{+hq, +hk}, Tuple{+le, _}}}}:
      met.of(o, nl, vs, v, bs, start, size, w, q, k, xs, ca, l, hw, hq, hk, le, jx, fr, h, V.does(L.Fetch.code(), nl, vs, v, bs, xs, v, start, size, {==}, se, head))

# LEMMA turn. nl: the lane, o: its jump, no return; f, fs: the frames under which it goes on
def turn(+o: Bh.Jump, +nl: U32, +lane: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +q: U32, +k: U32, +xs: List<&2, U32>, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +f: Fl.Frame, +fs: S.Frames(), +ca: Cm.Calls(o),
  +la: Lane(vs, v, bs, start, size, w, q, k), +pl: Place(lane, own, es, ns, vs, v, n, ms, two, cs, s), +head: J.Runs(Ks.Turn.head(), vs, v, xs, v), +jx: J.Sets(vs, xs, Pt.Head.vars()), +un: Under(xs, n, cs, s, f, fs), +h: Nk.Part(o, nl, Kd.Fetched(nl, Me.St{vs, bs}))) -> Turned(o, nl, own, es, ns, vs, v, bs, start, size, xs, n, ms, two, cs, s, f, fs):
  from.met(o, nl, lane, own, es, ns, vs, v, bs, start, size, w, q, k, xs, n, ms, two, cs, s, f, fs, ca, la, pl, head, jx, un,
    met(o, nl, vs, v, bs, start, size, w, q, k, xs, ca, la, head, jx, frame.reads(lane, own, es, ns, vs, v, xs, n, ms, two, cs, s, f, fs, pl, un), h))
