# Before, in the turn in which a lane leaves
# ==========================================
#
# The jump goes on under a frame which is no return, and the lane is in the frame of its last entry (Join). LEMMA before: Before is then the run of ./lanes_leaves_run.bend, and no late result is looked at. LEMMA turn: with the mark before it and
# the end of the turn behind it, for each of the three jumps.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/slice_zero.bend as Z
import ./lanes_before.bend as Bf
import ./lanes_beside_none.bend as Bn
import ./lanes_joins.bend as Jo
import ./lanes_jumps.bend as J
import ./lanes_jumps_proof.bend as Jp
import ./lanes_last_jump.bend as Lj
import ./lanes_leave.bend as Lv
import ./lanes_leaves_code.bend as Co
import ./lanes_leaves_run.bend as Lr
import ./lanes_leaves_show.bend as Lw
import ./lanes_leaves_words.bend as Wo
import ./lanes_places.bend as Pc
import ./lanes_state.bend as S
import ./lanes_steps.bend as T

def Vals() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

def Found() -> Vals():
  [G.KL(), G.KH(), G.KF(), G.Goes()]

def Long(+vs: Vals()) -> Data:
  {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}

# the instruction: its code, the operands, the word d, the late value q and the turns k that are left. g: the first word of the frame
type Ins is Data:
  Ins.ins{c: U32, xl: U32, xh: U32, yl: U32, yh: U32, d: U32, g: U32, q: U32, k: U32}

def Low(i: Ins) -> U32:
  match i:
    case Ins.ins{+c, xl, _, yl, _, _, _, _, _}:
      J.Jump.word(c, xl, yl)

def High(i: Ins) -> U32:
  match i:
    case Ins.ins{+c, _, xh, _, yh, _, _, _, _}:
      J.Jump.word(c, xh, yh)

# the lane has the instruction
def Has(i: Ins, +vs: Vals()) -> Data:
  match i:
    case Ins.ins{+c, +xl, +xh, +yl, +yh, +d, +g, +q, +k}:
      Gc.And(Gc.And(S.Vars.has(vs, Ma.Code(), c), Gc.And(S.Vars.has(vs, Ma.XL(), xl), Gc.And(S.Vars.has(vs, Ma.XHi(), xh), Gc.And(S.Vars.has(vs, Ma.YL(), yl), S.Vars.has(vs, Ma.YHi(), yh))))),
        Gc.And(S.Vars.has(vs, Ma.PD(), d), Gc.And(S.Vars.has(vs, G.Late.var(), q), S.Vars.has(vs, Ma.Left(), k))))

# it goes on under a frame, and is no return
def Under(i: Ins, +v: Mm.Buffers) -> Data:
  match i:
    case Ins.ins{+c, +xl, +xh, +yl, +yh, +d, +g, +q, +k}:
      Gc.And(Gc.And({Bool.and(J.Jump.is_goto(c), U32.is_eq(xh, 1920)) == False{} : Bool}, {Bool.and(J.Jump.is_goto(c), U32.is_eq(J.Jump.word(c, xl, yl), G.Bottom.bytes())) == False{} : Bool}),
        Gc.And(Gc.And({J.Jump.is_frame(J.Jump.word(c, xh, yh)) == True{} : Bool}, {Bool.and(J.Jump.is_goto(c), U32.is_eq(g, xl)) == False{} : Bool}), Gc.And({Me.Read(v, 1, U32.shrn(J.Jump.word(c, xl, yl), 2n)) == Some{g} : Maybe<&2, U32>}, {J.Jump.learns(q, k) == False{} : Bool})))

def way(+c: U32, +xl: U32, +h: U32, +g: U32, +f: {J.Jump.is_frame(h) == True{} : Bool}, +n: {Bool.and(J.Jump.is_goto(c), U32.is_eq(g, xl)) == False{} : Bool}) -> {J.Jump.way(c, xl, h, g) == J.Way.under{} : J.Way}:
  %Equal.sym(Bool, J.Jump.is_frame(h), True{}, f) : {Bool.pick(J.Way, _, Bool.pick(J.Way, Bool.and(J.Jump.is_goto(c), U32.is_eq(g, xl)), J.Way.back{}, J.Way.under{}), J.Way.none{}) == J.Way.under{} : J.Way}
  %Equal.sym(Bool, Bool.and(J.Jump.is_goto(c), U32.is_eq(g, xl)), False{}, n) : {Bool.pick(J.Way, _, J.Way.back{}, J.Way.under{}) == J.Way.under{} : J.Way}
  {==}

# ws: when the walk begins. The rest as Lr.Ran
def Came(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +vs: Vals(), +v: Mm.Buffers, +two: Nat, +b: Bool, +g: U32, +gh: U32, +hp: Nat, +b0: Nat, +l: Nat, +e: U32, +pc: U32, +a0: U32) -> Type:
  Sigma<Vals(), ws => Sigma<Vals(), zs => Sigma<U32, ph => Sigma<U32, fl => Sigma<U32, fh => Sigma<Lr.Ones(), os => Sigma<Mm.Buffers, cs => Sigma<Vals(), ts => Sigma<Mm.Buffers, ds => Sigma<Vals(), xs =>
    J.Runs(G.Before(), vs, v, xs, Lw.Left(two, ds)) & Gc.And(J.Sets(vs, ws, Found()), J.Sets(ws, zs, Bn.Begin.vars())) & Co.Done(zs, v, two, b, id, hp, b0, S.Bytes(l), g, gh, ph, fl, fh, e, os, pc, a0, cs, ts, ds, xs) & Gc.And(Wo.Like(Pc.Ones(own, as), os), {List.length(&2, Lv.One, os) == J.Offered(own, as) : Nat})>>>>>>>>>>

# what the law Before.lates.law gives behind its head, for the way under
def Next(+vs: Vals(), +v: Mm.Buffers, +ws: Vals()) -> Type:
  @+ds: Vals() -> @+u: Mm.Buffers -> J.Runs(G.Under(), ws, v, ds, u) -> @+gs: U32 -> @+t: U32 -> @+f: U32 -> @+p: U32 -> S.Vars.has(ds, G.Goes(), gs) -> S.Vars.has(ds, G.Taken(), t) -> S.Vars.has(ds, G.Fail(), f) -> S.Vars.has(ds, G.Late.var(), p) ->
    @+es: Vals() -> @+w: Mm.Buffers -> J.Runs(J.Late.code(J.Jump.lates(gs, t, f, p)), ds, u, es, w) -> J.Runs(G.Before(), vs, v, es, w)

def sets.long(+vs: Vals(), +ws: Vals(), +js: Vals(), +l: Long(vs), j: J.Sets(vs, ws, js)) -> Le.Room(ws):
  T.room(ws, Jo.long.sets(vs, ws, js, l, j))

def taken(+xs: Vals(), +pc: U32, h: Lr.Ends(xs, pc)) -> S.Vars.has(xs, G.Taken(), 1):
  ((_, t), _) = h
  t

def came.of(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +vs: Vals(), +v: Mm.Buffers, +two: Nat, +b: Bool, +g: U32, +gh: U32, +hp: Nat, +b0: Nat, +l: Nat, +e: U32, +pc: U32, +a0: U32, +ws: Vals(), +go: U32, +q: U32, +lv: Long(vs), +js: J.Sets(vs, ws, Found()), +hg: S.Vars.has(ws, G.Goes(), go), +hj: S.Vars.has(vs, G.Join(), 1), +hf: S.Vars.has(vs, G.Fail(), 0), +hq: S.Vars.has(vs, G.Late.var(), q), next: Next(vs, v, ws),
  +zs: Vals(), +ph: U32, +fl: U32, +fh: U32, +os: Lr.Ones(), +cs: Mm.Buffers, +ts: Vals(), +ds: Mm.Buffers, +xs: Vals(), +run: J.Runs(G.Beside(), ws, v, xs, Lw.Left(two, ds)), +jz: J.Sets(ws, zs, Bn.Begin.vars()), +li: Gc.And(Wo.Like(Pc.Ones(own, as), os), {List.length(&2, Lv.One, os) == J.Offered(own, as) : Nat}), z: Lr.Seen(zs, two, id, hp, b0, os, pc, cs, ts, ds, xs) & Co.Done(zs, v, two, b, id, hp, b0, S.Bytes(l), g, gh, ph, fl, fh, e, os, pc, a0, cs, ts, ds, xs)) -> Came(own, as, id, vs, v, two, b, g, gh, hp, b0, l, e, pc, a0):
  (+sn, d) = z
  +rv = {T.room(vs, lv) : Le.Room(vs)}
  +rw = {sets.long(vs, ws, Found(), lv, js) : Le.Room(ws)}
  +un = {Equal.trans(End(), Me.Code.run(G.Under(), 0, 0, 0, ws, v), Me.Code.run(G.Beside(), 0, 0, 0, ws, v), Some{Me.St{xs, Lw.Left(two, ds)}}, Jp.under.law()(ws)(v)(True{})(T.sets.stay(vs, ws, Found(), G.Join(), 1, rv, {==}, js, hj)), run) : J.Runs(G.Under(), ws, v, xs, Lw.Left(two, ds))}
  +fz = {Bn.stays(ws, zs, G.Fail(), 0, rw, {==}, jz, T.sets.stay(vs, ws, Found(), G.Fail(), 0, rv, {==}, js, hf)) : S.Vars.has(zs, G.Fail(), 0)}
  +qz = {Bn.stays(ws, zs, G.Late.var(), q, rw, {==}, jz, T.sets.stay(vs, ws, Found(), G.Late.var(), q, rv, {==}, js, hq)) : S.Vars.has(zs, G.Late.var(), q)}
  +gz = {Bn.stays(ws, zs, G.Goes(), go, rw, {==}, jz, hg) : S.Vars.has(zs, G.Goes(), go)}
  +bef = {next(xs)(Lw.Left(two, ds))(un)(go)(1)(0)(q)(Lr.stays(zs, two, id, hp, b0, os, pc, cs, ts, ds, xs, G.Goes(), go, ((({==}, {==}), {==}), ({==}, {==})), gz, sn))(taken(xs, pc, Lr.at.end(zs, two, id, hp, b0, os, pc, cs, ts, ds, xs, sn)))(Lr.stays(zs, two, id, hp, b0, os, pc, cs, ts, ds, xs, G.Fail(), 0, ((({==}, {==}), {==}), ({==}, {==})), fz, sn))(Lr.stays(zs, two, id, hp, b0, os, pc, cs, ts, ds, xs, G.Late.var(), q, ((({==}, {==}), {==}), ({==}, {==})), qz, sn))(xs)(Lw.Left(two, ds))(
    %Equal.sym(Bool, J.Jump.lates(go, 1, 0, q), False{}, Lr.quiet(go, q)) : J.Runs(J.Late.code(_), xs, Lw.Left(two, ds), xs, Lw.Left(two, ds)); {==}) : J.Runs(G.Before(), vs, v, xs, Lw.Left(two, ds))}
  (ws, (zs, (ph, (fl, (fh, (os, (cs, (ts, (ds, (xs, (bef, ((js, jz), (d, li)))))))))))))

def came(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +vs: Vals(), +v: Mm.Buffers, +two: Nat, +b: Bool, +g: U32, +gh: U32, +hp: Nat, +b0: Nat, +l: Nat, +e: U32, +pc: U32, +a0: U32, +ws: Vals(), +go: U32, +q: U32, +lv: Long(vs), +js: J.Sets(vs, ws, Found()), +hg: S.Vars.has(ws, G.Goes(), go), +hj: S.Vars.has(vs, G.Join(), 1), +hf: S.Vars.has(vs, G.Fail(), 0), +hq: S.Vars.has(vs, G.Late.var(), q), next: Next(vs, v, ws),
  r: Lr.Ran(own, as, id, ws, v, two, b, g, gh, hp, b0, l, e, pc, a0)) -> Came(own, as, id, vs, v, two, b, g, gh, hp, b0, l, e, pc, a0):
  match r:
    case Tuple{+zs, Tuple{+ph, Tuple{+fl, Tuple{+fh, Tuple{+os, Tuple{+cs, Tuple{+ts, Tuple{+ds, Tuple{+xs, Tuple{+run, Tuple{+jz, Tuple{d, +li}}}}}}}}}}}}:
      came.of(own, as, id, vs, v, two, b, g, gh, hp, b0, l, e, pc, a0, ws, go, q, lv, js, hg, hj, hf, hq, next, zs, ph, fl, fh, os, cs, ts, ds, xs, run, jz, li, Lr.seen(zs, v, two, b, id, hp, b0, S.Bytes(l), g, gh, ph, fl, fh, e, os, pc, a0, cs, ts, ds, xs, d))

def Given(+vs: Vals(), +v: Mm.Buffers, +c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +g: U32) -> Type:
  Sigma<Vals(), ws => J.Sets(vs, ws, Found()) & S.Vars.has(ws, G.KL(), J.Jump.word(c, xl, yl)) & S.Vars.has(ws, G.KH(), J.Jump.word(c, xh, yh)) & S.Vars.has(ws, G.KF(), Bool.pick(U32, J.Jump.is_goto(c), xl, d)) & S.Vars.has(ws, G.Goes(), U32.or(J.Bit(J.Jump.is_goto(c)), U32.shrn(c, 7n))) &
    @+ds: Vals() -> @+u: Mm.Buffers -> J.Runs(J.Way.code(J.Jump.way(c, xl, J.Jump.word(c, xh, yh), g)), ws, v, ds, u) -> @+gs: U32 -> @+t: U32 -> @+f: U32 -> @+p: U32 -> S.Vars.has(ds, G.Goes(), gs) -> S.Vars.has(ds, G.Taken(), t) -> S.Vars.has(ds, G.Fail(), f) -> S.Vars.has(ds, G.Late.var(), p) ->
      @+es: Vals() -> @+w: Mm.Buffers -> J.Runs(J.Late.code(J.Jump.lates(gs, t, f, p)), ds, u, es, w) -> J.Runs(G.Before(), vs, v, es, w)>

def before.of(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +vs: Vals(), +v: Mm.Buffers, +two: Nat, +b: Bool, +g: U32, +gh: U32, +hp: Nat, +b0: Nat, +l: Nat, +e: U32, +pc: U32, +a0: U32, +c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +g1: U32, +q: U32, +d: U32, +lv: Long(vs), +hj: S.Vars.has(vs, G.Join(), 1), +hf: S.Vars.has(vs, G.Fail(), 0), +hq: S.Vars.has(vs, G.Late.var(), q), +f1: {J.Jump.is_frame(J.Jump.word(c, xh, yh)) == True{} : Bool}, +f2: {Bool.and(J.Jump.is_goto(c), U32.is_eq(g1, xl)) == False{} : Bool},
  beside: @+ws: Vals() -> J.Sets(vs, ws, Found()) -> S.Vars.has(ws, G.KL(), J.Jump.word(c, xl, yl)) -> S.Vars.has(ws, G.KH(), J.Jump.word(c, xh, yh)) -> Lr.Ran(own, as, id, ws, v, two, b, g, gh, hp, b0, l, e, pc, a0), h: Given(vs, v, c, xl, xh, yl, yh, d, g1)) -> Came(own, as, id, vs, v, two, b, g, gh, hp, b0, l, e, pc, a0):
  match h:
    case Tuple{+ws, Tuple{+js, Tuple{+kl, Tuple{+kh, Tuple{_, Tuple{+go, next}}}}}}:
      came(own, as, id, vs, v, two, b, g, gh, hp, b0, l, e, pc, a0, ws, U32.or(J.Bit(J.Jump.is_goto(c)), U32.shrn(c, 7n)), q, lv, js, go, hj, hf, hq, +ds => +u => run => next(ds)(u)((%Equal.sym(J.Way, J.Jump.way(c, xl, J.Jump.word(c, xh, yh), g1), J.Way.under{}, way(c, xl, J.Jump.word(c, xh, yh), g1, f1, f2)) : J.Runs(J.Way.code(_), ws, v, ds, u); run)), beside(ws)(js)(kl)(kh))

# LEMMA. vs: where Jumps starts Before. beside: the run of Beside, for the variables with the keys
def before(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +vs: Vals(), +v: Mm.Buffers, +two: Nat, +b: Bool, +g: U32, +gh: U32, +hp: Nat, +b0: Nat, +l: Nat, +e: U32, +pc: U32, +a0: U32, i: Ins, +lv: Long(vs), +hj: S.Vars.has(vs, G.Join(), 1), +hf: S.Vars.has(vs, G.Fail(), 0), hi: Has(i, vs), un: Under(i, v),
  beside: @+ws: Vals() -> J.Sets(vs, ws, Found()) -> S.Vars.has(ws, G.KL(), Low(i)) -> S.Vars.has(ws, G.KH(), High(i)) -> Lr.Ran(own, as, id, ws, v, two, b, g, gh, hp, b0, l, e, pc, a0)) -> Came(own, as, id, vs, v, two, b, g, gh, hp, b0, l, e, pc, a0):
  match i hi un beside:
    case Ins.ins{+c, +xl, +xh, +yl, +yh, +d, +g1, +q, +k} Tuple{Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, +h5}}}}, Tuple{+h6, Tuple{+h7, +h8}}} Tuple{Tuple{+n1, +n2}, Tuple{Tuple{+f1, +f2}, +rd}} beside:
      before.of(own, as, id, vs, v, two, b, g, gh, hp, b0, l, e, pc, a0, c, xl, xh, yl, yh, g1, q, d, lv, hj, hf, h7, f1, f2, beside, Bf.before.lates.law()(vs)(v)(c)(xl)(xh)(yl)(yh)(d)(g1)(q)(k)(lv)(h1)(h2)(h3)(h4)(h5)(h6)(h7)(h8)(n1)(n2)(Inr{rd}))
