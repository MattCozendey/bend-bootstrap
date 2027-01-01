# The pass in which a lane leaves
# ===============================
#
# G.Group.turn for a jump that only comes to ./lanes_leaves_before.bend: the head, the mark, Jumps with Before, and the end of the turn of ./lanes_taken.bend. LEMMA turn: the whole turn, on what the lane sees. LEMMA pass: the same pass on the buffers.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/run.bend as R
import ./lanes_beside_none.bend as Bn
import ./lanes_joins.bend as Jo
import ./lanes_jump_steps.bend as Js
import ./lanes_jumps.bend as J
import ./lanes_last_jump.bend as Lj
import ./lanes_leave.bend as Lv
import ./lanes_leaves_before.bend as Lb
import ./lanes_leaves_code.bend as Co
import ./lanes_leaves_run.bend as Lr
import ./lanes_leaves_show.bend as Lw
import ./lanes_leaves_words.bend as Wo
import ./lanes_on_view.bend as V
import ./lanes_pass_behind.bend as Bh
import ./lanes_places.bend as Pc
import ./lanes_pops_turn.bend as Pt
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_taken_turn.bend as Tk

def Vals() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

# The turn around Before
# ----------------------

def cases(o: Bh.Jump, +vs: Vals(), +v: Mm.Buffers) -> {R.Run(G.Group.cases(Ma.Ops.all()), Bh.Number(o), 0, vs, v) == R.Run(Bh.Op(o), Bh.Number(o), Bh.Number(o), vs, v) : R.End()}:
  match o:
    case Bh.Jump.one{}:
      {==}
    case Bh.Jump.two{}:
      {==}
    case Bh.Jump.goto{}:
      {==}

# as Pt.around, for the three jumps
def around(+o: Bh.Jump, +vs: Vals(), +v: Mm.Buffers, +xs: Vals(), +c: U32, +g: U32, +ws: Vals(), +u: Mm.Buffers, +head: J.Runs(Ks.Turn.head(), vs, v, xs, v), +hc: S.Vars.has(xs, Ma.Code(), c), +co: Js.Codes(o, c), +mark: Gt.Runs(Bh.Op(o), Bh.Number(o), Bh.Number(o), xs, v, Pt.On(xs, g), v), tail: J.Runs(Gt.Group.tail(), Pt.On(xs, g), v, ws, u)) ->
  J.Runs(G.Group.turn(), vs, v, ws, u):
  +k = Bh.Number(o)
  +code = {R.bin(Sh.Bin.and{}, Ma.V(Ma.Code()), Ma.K(127), xs, v, c, 127, k, hc, {==}, Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.and(c, 127), k, Js.number(o, c, co))) : R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), xs, v, k)}
  %Equal.sym(Sh.Code, G.Group.turn(), Ks.Seq(Ks.Turn.head(), Gt.Group.sw()), Gt.group.split()) : J.Runs(_, vs, v, ws, u)
  K.trans3(R.End(), R.Run(Ks.Seq(Ks.Turn.head(), Gt.Group.sw()), 0, 0, vs, v), R.Run(Gt.Group.sw(), 0, 0, xs, v), R.Run(Gt.Group.tail(), 0, 0, Pt.On(xs, g), v), Some{Me.St{ws, u}}, Gt.after(Gt.Group.sw(), vs, v, xs, v, head),
    Gt.chosen(G.Group.cases(Ma.Ops.all()), Gt.Group.tail(), k, xs, v, Pt.On(xs, g), v, code, Equal.trans(R.End(), R.Run(G.Group.cases(Ma.Ops.all()), k, 0, xs, v), R.Run(Bh.Op(o), k, k, xs, v), Some{Me.St{Pt.On(xs, g), v}}, cases(o, xs, v), mark)), tail)

# the variables at the end of the turn. xs: behind Before
def Fs(+k: U32, +pc: U32, +xs: Vals()) -> Vals():
  Le.Puts(Tk.New(U32.is_ne(k, 0), pc, k), Me.With(U32, xs, G.Goes(), 0, 0))

def On.start(+xs: Vals(), +g: U32) -> Vals():
  Lj.Start(Pt.On(xs, g))

# fs: behind the turn; ws: when the walk begins. The rest as Lr.Ran
def Turned(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +vs: Vals(), +x0: Vals(), +gm: U32, +k: U32, +v: Mm.Buffers, +two: Nat, +b: Bool, +g: U32, +gh: U32, +hp: Nat, +b0: Nat, +l: Nat, +e: U32, +pc: U32, +a0: U32) -> Type:
  Sigma<Vals(), ws => Sigma<Vals(), zs => Sigma<U32, ph => Sigma<U32, fl => Sigma<U32, fh => Sigma<Lr.Ones(), os => Sigma<Mm.Buffers, cs => Sigma<Vals(), ts => Sigma<Mm.Buffers, ds => Sigma<Vals(), xs =>
    J.Runs(G.Group.turn(), vs, v, Fs(k, pc, xs), Lw.Left(two, ds)) & Gc.And(J.Sets(On.start(x0, gm), ws, Lb.Found()), J.Sets(ws, zs, Bn.Begin.vars())) & Co.Done(zs, v, two, b, id, hp, b0, S.Bytes(l), g, gh, ph, fl, fh, e, os, pc, a0, cs, ts, ds, xs) & Gc.And(Wo.Like(Pc.Ones(own, as), os), {List.length(&2, Lv.One, os) == J.Offered(own, as) : Nat})>>>>>>>>>>

# what the turn has after its head x0. gm: the mark, c: the code, k: the turns that are left
def Headed(+o: Bh.Jump, +vs: Vals(), +x0: Vals(), +v: Mm.Buffers, +gm: U32, +c: U32, +k: U32) -> Data:
  Gc.And(Gc.And(J.Runs(Ks.Turn.head(), vs, v, x0, v), Gc.And(Lb.Long(x0), Gt.Runs(Bh.Op(o), Bh.Number(o), Bh.Number(o), x0, v, Pt.On(x0, gm), v))), Gc.And(Gc.And(S.Vars.has(x0, Ma.Code(), c), Js.Codes(o, c)),
    Gc.And(Gc.And({U32.is_ne(gm, 0) == True{} : Bool}, S.Vars.has(x0, G.Again(), 0)), Gc.And(S.Vars.has(x0, Ma.Sp(), 1), Gc.And(S.Vars.has(x0, Ma.Left(), k), S.Vars.has(x0, G.Fail(), 0))))))

def long.start(+xs: Vals(), +g: U32, +l: Lb.Long(xs)) -> Lb.Long(On.start(xs, g)):
  Jo.long.sets(Pt.On(xs, g), On.start(xs, g), Jo.Begun(), Jo.long.sets(xs, Pt.On(xs, g), [G.Goes()], l, Pt.on(xs, g)), Jo.start(Pt.On(xs, g)))

def Start.vars() -> Vals():
  List.append(&2, U32, [G.Goes()], Jo.Begun())

def start.sets(+xs: Vals(), +g: U32) -> J.Sets(xs, On.start(xs, g), Start.vars()):
  T.sets.then(xs, Pt.On(xs, g), On.start(xs, g), [G.Goes()], Jo.Begun(), Pt.on(xs, g), Jo.start(Pt.On(xs, g)))

# a variable from the head to the end of Before
def through(+x0: Vals(), +gm: U32, +ws: Vals(), +zs: Vals(), +two: Nat, +id: Nat, +a: Nat, +ba: Nat, +os: Lr.Ones(), +pc: U32, +cs: Mm.Buffers, +ts: Vals(), +ds: Mm.Buffers, +xs: Vals(), +l: Lb.Long(x0), +js: J.Sets(On.start(x0, gm), ws, Lb.Found()), +jz: J.Sets(ws, zs, Bn.Begin.vars()), +j: U32, +y: U32, +n1: {Bt.Numbers.has(Start.vars(), j) == False{} : Bool}, +n2: {Bt.Numbers.has(Lb.Found(), j) == False{} : Bool}, +n3: {Bt.Numbers.has(Bn.Begin.vars(), j) == False{} : Bool}, +f: Lr.Free(j), +h: S.Vars.has(x0, j, y), +sn: Lr.Seen(zs, two, id, a, ba, os, pc, cs, ts, ds, xs)) -> S.Vars.has(xs, j, y):
  +s0 = {On.start(x0, gm) : Vals()}
  +ls = {long.start(x0, gm, l) : Lb.Long(s0)}
  Lr.stays(zs, two, id, a, ba, os, pc, cs, ts, ds, xs, j, y, f, Bn.stays(ws, zs, j, y, Lb.sets.long(s0, ws, Lb.Found(), ls, js), n3, jz, T.sets.stay(s0, ws, Lb.Found(), j, y, T.room(s0, ls), n2, js, T.sets.stay(x0, s0, Start.vars(), j, y, T.room(x0, l), n1, start.sets(x0, gm), h))), sn)

def taken(+xs: Vals(), +pc: U32, h: Lr.Ends(xs, pc)) -> S.Vars.has(xs, G.Taken(), 1):
  ((_, t), _) = h
  t

def many(+xs: Vals(), +pc: U32, h: Lr.Ends(xs, pc)) -> S.Vars.has(xs, Ma.Many.var(), 0):
  (_, (m, _)) = h
  m

def next(+xs: Vals(), +pc: U32, h: Lr.Ends(xs, pc)) -> S.Vars.has(xs, Ma.Next(), pc):
  (_, (_, (m, _))) = h
  m

# the operation does not look at the number of its case
def numbered(o: Bh.Jump, +xs: Vals(), +v: Mm.Buffers) -> {R.Run(Bh.Op(o), 0, 0, xs, v) == R.Run(Bh.Op(o), Bh.Number(o), Bh.Number(o), xs, v) : R.End()}:
  match o:
    case Bh.Jump.one{}:
      {==}
    case Bh.Jump.two{}:
      {==}
    case Bh.Jump.goto{}:
      {==}

# LEMMA
def marked(+o: Bh.Jump, +xs: Vals(), +v: Mm.Buffers, +g: U32, +h: J.Runs(Bh.Op(o), xs, v, Pt.On(xs, g), v)) -> Gt.Runs(Bh.Op(o), Bh.Number(o), Bh.Number(o), xs, v, Pt.On(xs, g), v):
  %numbered(o, xs, v) : {_ == Some{Me.St{Pt.On(xs, g), v}} : R.End()}
  h

def turned(+o: Bh.Jump, +c: U32, +own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +vs: Vals(), +x0: Vals(), +gm: U32, +k: U32, +v: Mm.Buffers, +two: Nat, +b: Bool, +g: U32, +gh: U32, +hp: Nat, +b0: Nat, +l: Nat, +e: U32, +pc: U32, +a0: U32, +ws: Vals(), +zs: Vals(), +ph: U32, +fl: U32, +fh: U32, +os: Lr.Ones(), +cs: Mm.Buffers, +ts: Vals(), +ds: Mm.Buffers, +xs: Vals(), +bef: J.Runs(G.Before(), On.start(x0, gm), v, xs, Lw.Left(two, ds)), +js: J.Sets(On.start(x0, gm), ws, Lb.Found()), +jz: J.Sets(ws, zs, Bn.Begin.vars()), +li: Gc.And(Wo.Like(Pc.Ones(own, as), os), {List.length(&2, Lv.One, os) == J.Offered(own, as) : Nat}), hd: Headed(o, vs, x0, v, gm, c, k), z: Lr.Seen(zs, two, id, hp, b0, os, pc, cs, ts, ds, xs) & Co.Done(zs, v, two, b, id, hp, b0, S.Bytes(l), g, gh, ph, fl, fh, e, os, pc, a0, cs, ts, ds, xs)) -> Turned(own, as, id, vs, x0, gm, k, v, two, b, g, gh, hp, b0, l, e, pc, a0):
  match hd z:
    case Tuple{Tuple{+head, Tuple{+l0, +mk}}, Tuple{Tuple{+hc, +co}, Tuple{Tuple{+gn, +ha}, Tuple{+hs, Tuple{+hk, +hf}}}}} Tuple{+sn, d}:
      +u = {Lw.Left(two, ds) : Mm.Buffers}
      +y0 = {Pt.On(x0, gm) : Vals()}
      +ys = {Me.With(U32, xs, G.Goes(), 0, 0) : Vals()}
      +en = {Lr.at.end(zs, two, id, hp, b0, os, pc, cs, ts, ds, xs, sn) : Lr.Ends(xs, pc)}
      +rx = {T.room.run(G.Before(), On.start(x0, gm), v, xs, u, bef, long.start(x0, gm, l0)) : Le.Room(xs)}
      +jg = {([Le.Known{G.Goes(), 0}], ({==}, ({==}, {==}))) : J.Sets(xs, ys, [G.Goes()])}
      +r0 = {T.room(x0, l0) : Le.Room(x0)}
      +jj = {Tk.jumps(y0, v, xs, u, 0, T.sets.stay(x0, On.start(x0, gm), Start.vars(), Ma.Sp(), 1, r0, {==}, start.sets(x0, gm), hs), bef, taken(xs, pc, en), through(x0, gm, ws, zs, two, id, hp, b0, os, pc, cs, ts, ds, xs, l0, js, jz, G.Fail(), 0, {==}, {==}, {==}, ((({==}, {==}), {==}), ({==}, {==})), hf, sn)) : J.Runs(G.Jumps(), y0, v, ys, u)}
      +ag = {T.sets.stay(xs, ys, [G.Goes()], G.Again(), 0, rx, {==}, jg, through(x0, gm, ws, zs, two, id, hp, b0, os, pc, cs, ts, ds, xs, l0, js, jz, G.Again(), 0, {==}, {==}, {==}, ((({==}, {==}), {==}), ({==}, {==})), ha, sn)) : S.Vars.has(ys, G.Again(), 0)}
      +both = {Lj.pair(G.Jumps(), G.Top.late(), y0, v, ys, u, ys, u, jj, Lj.when.no(G.V(G.Again()), Ma.Let(G.Again(), G.K(0), G.Top()), Ma.End(), ys, u, 0, ys, u, ag, {==}, {==})) : J.Runs(G.Seq(G.Jumps(), G.Top.late()), y0, v, ys, u)}
      +end = {Tk.ends(o, U32.is_ne(k, 0), ys, u, c, pc, k, Le.room.puts([Le.Known{G.Goes(), 0}], xs, rx), T.sets.stay(xs, ys, [G.Goes()], Ma.Code(), c, rx, {==}, jg, through(x0, gm, ws, zs, two, id, hp, b0, os, pc, cs, ts, ds, xs, l0, js, jz, Ma.Code(), c, {==}, {==}, {==}, ((({==}, {==}), {==}), ({==}, {==})), hc, sn)), co, T.sets.stay(xs, ys, [G.Goes()], Ma.Many.var(), 0, rx, {==}, jg, many(xs, pc, en)), T.sets.stay(xs, ys, [G.Goes()], Ma.Next(), pc, rx, {==}, jg, next(xs, pc, en)),
        T.sets.stay(xs, ys, [G.Goes()], Ma.Left(), k, rx, {==}, jg, through(x0, gm, ws, zs, two, id, hp, b0, os, pc, cs, ts, ds, xs, l0, js, jz, Ma.Left(), k, {==}, {==}, {==}, ((({==}, {==}), {==}), ({==}, {==})), hk, sn)), {==}) : J.Runs(Ma.Tested(Ks.Turn.tail()), ys, u, Fs(k, pc, xs), u)}
      +run = {around(o, vs, v, x0, c, gm, Fs(k, pc, xs), u, head, hc, co, mk, Pt.rest(y0, v, gm, ys, u, Fs(k, pc, xs), u, Le.knows([Le.Known{G.Goes(), gm}], x0, G.Goes(), gm, r0, {==}, {==}), T.sets.stay(x0, y0, [G.Goes()], G.Again(), 0, r0, {==}, Pt.on(x0, gm), ha), gn, both, end)) : J.Runs(G.Group.turn(), vs, v, Fs(k, pc, xs), u)}
      (ws, (zs, (ph, (fl, (fh, (os, (cs, (ts, (ds, (xs, (run, ((js, jz), (d, li)))))))))))))

# LEMMA
def turn(+o: Bh.Jump, +c: U32, +own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +vs: Vals(), +x0: Vals(), +gm: U32, +k: U32, +v: Mm.Buffers, +two: Nat, +b: Bool, +g: U32, +gh: U32, +hp: Nat, +b0: Nat, +l: Nat, +e: U32, +pc: U32, +a0: U32, +hd: Headed(o, vs, x0, v, gm, c, k), h: Lb.Came(own, as, id, On.start(x0, gm), v, two, b, g, gh, hp, b0, l, e, pc, a0)) -> Turned(own, as, id, vs, x0, gm, k, v, two, b, g, gh, hp, b0, l, e, pc, a0):
  match h:
    case Tuple{+ws, Tuple{+zs, Tuple{+ph, Tuple{+fl, Tuple{+fh, Tuple{+os, Tuple{+cs, Tuple{+ts, Tuple{+ds, Tuple{+xs, Tuple{+bef, Tuple{Tuple{+js, +jz}, Tuple{d, +li}}}}}}}}}}}}}:
      turned(o, c, own, as, id, vs, x0, gm, k, v, two, b, g, gh, hp, b0, l, e, pc, a0, ws, zs, ph, fl, fh, os, cs, ts, ds, xs, bef, js, jz, li, hd, Lr.seen(zs, v, two, b, id, hp, b0, S.Bytes(l), g, gh, ph, fl, fh, e, os, pc, a0, cs, ts, ds, xs, d))

# On the buffers
# --------------

# as Turned, where the lane n sees v of bs: its slice begins at start
def Passed(+n: U32, +bs: Mm.Buffers, +start: U32, +size: Nat, +own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +vs: Vals(), +x0: Vals(), +gm: U32, +k: U32, +v: Mm.Buffers, +two: Nat, +b: Bool, +g: U32, +gh: U32, +hp: Nat, +b0: Nat, +l: Nat, +e: U32, +pc: U32, +a0: U32) -> Type:
  Sigma<Vals(), ws => Sigma<Vals(), zs => Sigma<U32, ph => Sigma<U32, fl => Sigma<U32, fh => Sigma<Lr.Ones(), os => Sigma<Mm.Buffers, cs => Sigma<Vals(), ts => Sigma<Mm.Buffers, ds => Sigma<Vals(), xs =>
    V.Ended(G.Group.pass(), n, vs, bs, Fs(k, pc, xs), Lw.Left(two, ds), start, size) & Gc.And(J.Sets(On.start(x0, gm), ws, Lb.Found()), J.Sets(ws, zs, Bn.Begin.vars())) & Co.Done(zs, v, two, b, id, hp, b0, S.Bytes(l), g, gh, ph, fl, fh, e, os, pc, a0, cs, ts, ds, xs) & Gc.And(Wo.Like(Pc.Ones(own, as), os), {List.length(&2, Lv.One, os) == J.Offered(own, as) : Nat})>>>>>>>>>>

# LEMMA
def pass(+n: U32, +bs: Mm.Buffers, +start: U32, +size: Nat, +own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +vs: Vals(), +x0: Vals(), +gm: U32, +k: U32, +v: Mm.Buffers, +two: Nat, +b: Bool, +g: U32, +gh: U32, +hp: Nat, +b0: Nat, +l: Nat, +e: U32, +pc: U32, +a0: U32, +st: S.Vars.has(vs, G.Stage(), 0), +se: V.Sees(vs, v, bs, start, size), h: Turned(own, as, id, vs, x0, gm, k, v, two, b, g, gh, hp, b0, l, e, pc, a0)) -> Passed(n, bs, start, size, own, as, id, vs, x0, gm, k, v, two, b, g, gh, hp, b0, l, e, pc, a0):
  match h:
    case Tuple{+ws, Tuple{+zs, Tuple{+ph, Tuple{+fl, Tuple{+fh, Tuple{+os, Tuple{+cs, Tuple{+ts, Tuple{+ds, Tuple{+xs, Tuple{+run, more}}}}}}}}}}}:
      (ws, (zs, (ph, (fl, (fh, (os, (cs, (ts, (ds, (xs, (V.does(G.Group.pass(), n, vs, v, bs, Fs(k, pc, xs), Lw.Left(two, ds), start, size, Gt.pass.local(), se, Gt.skip(Ma.V(G.Stage()), Gt.Group.boards(), G.Group.turn(), 0, 0, vs, v, Fs(k, pc, xs), Lw.Left(two, ds), st, run)), more)))))))))))
