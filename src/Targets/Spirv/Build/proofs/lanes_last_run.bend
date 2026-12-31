# The jump that ends a turn, with its operation
# =============================================
#
# LEMMA run: Jumps for the return to the bottom frame, from the lane as it is after the head of its turn and the mark, on the view of its slice. It has an end, and this end is said: the mode off is none now, the lane goes on
# at the function of the frame, and of the buffers only the word of the mode is new.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/lets.bend as Le
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_jumps_proof.bend as Jp
import ./lanes_steps.bend as T
import ./lanes_note_run.bend as Nr
import ./lanes_before.bend as Bf
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ./lanes_bottom.bend as Bo
import ./lanes_last_jump.bend as Lj
import ./lanes_goto.bend as Go

# what the variables of the lane are. xl: the function of the bottom frame, d: how many words the jump gives, e: where they go
def Known(+vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +xl: U32, +xh: U32, +yh: U32, +m: U32, +w: U32, +q: U32, +k: U32, +d: U32, +e: U32, +a: U32, +p: U32) -> Data:
  Gc.And(S.Vars.has(vs, Ma.Code(), J.Goto()), Gc.And(S.Vars.has(vs, Ma.XL(), xl), Gc.And(S.Vars.has(vs, Ma.XHi(), xh), Gc.And(S.Vars.has(vs, Ma.YL(), G.Bottom.bytes()), Gc.And(S.Vars.has(vs, Ma.YHi(), yh), Gc.And(S.Vars.has(vs, G.On(), 1), Gc.And(S.Vars.has(vs, G.Mode(), m), Gc.And(S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), Gc.And(S.Vars.has(vs, G.Join(), 0), Gc.And(S.Vars.has(vs, G.Watch(), w), Gc.And(S.Vars.has(vs, G.Late.var(), q), Gc.And(S.Vars.has(vs, Ma.Left(), k), Gc.And(S.Vars.has(vs, Ma.Sp(), 1), Gc.And(S.Vars.has(vs, G.Fail(), 0), Gc.And(S.Vars.has(vs, Ma.PD(), d), Gc.And(S.Vars.has(vs, Ma.PE(), e), Gc.And(S.Vars.has(vs, Ma.Alt(), a), S.Vars.has(vs, Ma.Fp(), p))))))))))))))))))

# what the buffers have. No checkpoint, the function xl is there and takes these words, and the frame has it in its first word
def There(+v: Mm.Buffers, +two: Nat, +xl: U32, +m: U32, +d: U32) -> Data:
  Gc.And({Me.Read(v, 1, Bo.Bottom.word()) == Some{xl} : Maybe<&2, U32>}, Gc.And(S.Link.is(v, two, G.At.ground(), 0), Gc.And(S.Link.is(v, two, G.At.mode(), m), {Me.Read(v, 3, xl) == Some{d} : Maybe<&2, U32>})))

def Fits(+xh: U32, +w: U32, +q: U32, +k: U32) -> Data:
  Gc.And({U32.is_eq(xh, 1920) == False{} : Bool}, Gc.And({U32.is_eq(G.Bottom.bytes(), w) == False{} : Bool}, Gc.And({J.Jump.learns(q, k) == False{} : Bool}, {U32.and(q, 1) == 0 : U32})))

# nobody stops and nobody shows, wherever the operation ends
def Quiet(+vs: List<&2, U32>, +v: Mm.Buffers) -> Type:
  @+ws: List<&2, U32> -> @+u: Mm.Buffers -> @+xs: List<&2, U32> -> J.Sets(Lj.Start(vs), ws, Bo.Bottom.vars()) -> J.Sets(ws, xs, Go.Goto.vars()) -> J.Runs(G.Before(), Lj.Start(vs), v, ws, u) -> J.Runs(Ma.Op.code(Ma.Op.goto_one{}), ws, u, xs, u) -> S.Vars.has(xs, G.Goes(), 1) -> Gc.And(R.Is(G.Due(), xs, u, 0), R.Is(G.Soon(), xs, u, 0))

# a variable that the start of Jumps does not set
def start(+vs: List<&2, U32>, +i: U32, +x: U32, +n1: {U32.is_eq(G.Taken(), i) == False{} : Bool}, +n2: {U32.is_eq(G.Goes(), i) == False{} : Bool}, h: S.Vars.has(vs, i, x)) -> S.Vars.has(Lj.Start(vs), i, x):
  Equal.trans(Maybe<&2, U32>, Me.At(U32, Lj.Start(vs), i, 0), Me.At(U32, vs, i, 0), Some{x}, Equal.trans(Maybe<&2, U32>, Me.At(U32, Lj.Start(vs), i, 0), Me.At(U32, Me.With(U32, vs, G.Taken(), 0, 0), i, 0), Me.At(U32, vs, i, 0),
    Le.with.other(Me.With(U32, vs, G.Taken(), 0, 0), G.Goes(), i, 0, 0, n2), Le.with.other(vs, G.Taken(), i, 0, 0, n1)), h)

def Ended(+vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +xl: U32, +xh: U32, +yh: U32, +m: U32, +w: U32, +q: U32, +k: U32, +d: U32, +e: U32, +a: U32, +p: U32) -> Type:
  Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, u => J.Runs(G.Jumps(), vs, v, Me.With(U32, Le.Puts(Go.Gs(xl, G.Bottom.bytes(), yh, e, a, p), ws), G.Goes(), 0, 0), u) & J.Sets(Lj.Start(vs), ws, Bo.Bottom.vars()) & J.Writes(v, u, [J.Link.word(two, G.At.mode())], Nil{}) &
    S.Vars.has(ws, G.Mode(), Bo.Moved(m)) & S.Link.is(u, two, G.At.mode(), Bo.Moved(m))>>

def slen(+vs: List<&2, U32>, +long: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}) -> {List.length(&2, U32, Lj.Start(vs)) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}:
  Equal.trans(Nat, List.length(&2, U32, Lj.Start(vs)), List.length(&2, U32, vs), Nat.add(U32.to_nat(G.Vars()), 2n), T.puts.len([Le.Known{G.Goes(), 0}, Le.Known{G.Taken(), 0}], vs), long)

def len.sets(+vs: List<&2, U32>, +ws: List<&2, U32>, +js: List<&2, U32>, +long: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, h: J.Sets(vs, ws, js)) -> {List.length(&2, U32, ws) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}:
  match h:
    case Tuple{+us, Tuple{+e, _}}:
      %Equal.sym(List<&2, U32>, ws, Le.Puts(us, vs), e) : {List.length(&2, U32, _) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}
      Equal.trans(Nat, List.length(&2, U32, Le.Puts(us, vs)), List.length(&2, U32, vs), Nat.add(U32.to_nat(G.Vars()), 2n), T.puts.len(us, vs), long)

def start.taken(+vs: List<&2, U32>, +r: Le.Room(vs)) -> S.Vars.has(Lj.Start(vs), G.Taken(), 0):
  Le.knows([Le.Known{G.Goes(), 0}, Le.Known{G.Taken(), 0}], vs, G.Taken(), 0, r, {==}, {==})

def from.quiet(+vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +xl: U32, +xh: U32, +yh: U32, +m: U32, +w: U32, +q: U32, +k: U32, +d: U32, +e: U32, +a: U32, +p: U32, +ws: List<&2, U32>, +u: Mm.Buffers, +long: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +bef: J.Runs(G.Before(), Lj.Start(vs), v, ws, u), +sets: J.Sets(Lj.Start(vs), ws, Bo.Bottom.vars()), +wr: J.Writes(v, u, [J.Link.word(two, G.At.mode())], Nil{}), +hm: S.Vars.has(ws, G.Mode(), Bo.Moved(m)), +lm: S.Link.is(u, two, G.At.mode(), Bo.Moved(m)),
  +sp: S.Vars.has(Lj.Start(vs), Ma.Sp(), 1), +ht: S.Vars.has(ws, G.Taken(), 0), +hf: S.Vars.has(ws, G.Fail(), 0), +hc: S.Vars.has(ws, Ma.Code(), J.Goto()), +op: J.Runs(Ma.Op.code(Ma.Op.goto_one{}), ws, u, Le.Puts(Go.Gs(xl, G.Bottom.bytes(), yh, e, a, p), ws), u), +gx: S.Vars.has(Le.Puts(Go.Gs(xl, G.Bottom.bytes(), yh, e, a, p), ws), G.Goes(), 1),
  h: Gc.And(R.Is(G.Due(), Le.Puts(Go.Gs(xl, G.Bottom.bytes(), yh, e, a, p), ws), u, 0), R.Is(G.Soon(), Le.Puts(Go.Gs(xl, G.Bottom.bytes(), yh, e, a, p), ws), u, 0))) -> Ended(vs, v, two, xl, xh, yh, m, w, q, k, d, e, a, p):
  match h:
    case Tuple{+due, +soon}:
      (ws, (u, (Lj.jumps(vs, v, ws, u, Le.Puts(Go.Gs(xl, G.Bottom.bytes(), yh, e, a, p), ws), u, sp, bef, ht, hf, hc, op, gx, due, soon), (sets, (wr, (hm, lm))))))

def from.bottom(+vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +xl: U32, +xh: U32, +yh: U32, +m: U32, +w: U32, +q: U32, +k: U32, +d: U32, +e: U32, +a: U32, +p: U32, +ws: List<&2, U32>, +u: Mm.Buffers, +long: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +kn: Known(vs, v, two, xl, xh, yh, m, w, q, k, d, e, a, p), +th: There(v, two, xl, m, d), +bef: J.Runs(G.Before(), Lj.Start(vs), v, ws, u), +sets: J.Sets(Lj.Start(vs), ws, Bo.Bottom.vars()), +wr: J.Writes(v, u, [J.Link.word(two, G.At.mode())], Nil{}),
  +hg: S.Vars.has(ws, G.Goes(), 1), +hm: S.Vars.has(ws, G.Mode(), Bo.Moved(m)), +lm: S.Link.is(u, two, G.At.mode(), Bo.Moved(m)), quiet: Quiet(vs, v)) -> Ended(vs, v, two, xl, xh, yh, m, w, q, k, d, e, a, p):
  match kn th:
    case Tuple{+h0, Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, Tuple{+h5, Tuple{+h6, Tuple{+h7, Tuple{+h8, Tuple{+h9, Tuple{+h10, Tuple{+h11, Tuple{+h12, Tuple{+h13, Tuple{+h14, Tuple{+h15, Tuple{+h16, +h17}}}}}}}}}}}}}}}}} Tuple{_, Tuple{_, Tuple{_, +f}}}:
      +rs = {T.room(Lj.Start(vs), slen(vs, long)) : Le.Room(Lj.Start(vs))}
      +lw = {len.sets(Lj.Start(vs), ws, Bo.Bottom.vars(), slen(vs, long), sets) : {List.length(&2, U32, ws) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}}
      +rw = {T.room(ws, lw) : Le.Room(ws)}
      +g = {Go.Gs(xl, G.Bottom.bytes(), yh, e, a, p) : Le.Sets()}
      +xs = {Le.Puts(g, ws) : List<&2, U32>}
      +f2 = {Equal.trans(Maybe<&2, U32>, Me.Read(u, 3, xl), Me.Read(v, 3, xl), Some{d}, T.stay(v, u, [J.Link.word(two, G.At.mode())], Nil{}, 3, xl, ({==}, {==}), wr), f) : {Me.Read(u, 3, xl) == Some{d} : Maybe<&2, U32>}}
      +op = {Go.goto(ws, xl, G.Bottom.bytes(), yh, d, e, a, p, u, lw, T.sets.stay(Lj.Start(vs), ws, Bo.Bottom.vars(), Ma.XL(), xl, rs, {==}, sets, start(vs, Ma.XL(), xl, {==}, {==}, h1)), T.sets.stay(Lj.Start(vs), ws, Bo.Bottom.vars(), Ma.YL(), G.Bottom.bytes(), rs, {==}, sets, start(vs, Ma.YL(), G.Bottom.bytes(), {==}, {==}, h3)), T.sets.stay(Lj.Start(vs), ws, Bo.Bottom.vars(), Ma.YHi(), yh, rs, {==}, sets, start(vs, Ma.YHi(), yh, {==}, {==}, h4)), T.sets.stay(Lj.Start(vs), ws, Bo.Bottom.vars(), Ma.PD(), d, rs, {==}, sets, start(vs, Ma.PD(), d, {==}, {==}, h14)), T.sets.stay(Lj.Start(vs), ws, Bo.Bottom.vars(), Ma.PE(), e, rs, {==}, sets, start(vs, Ma.PE(), e, {==}, {==}, h15)), T.sets.stay(Lj.Start(vs), ws, Bo.Bottom.vars(), Ma.Alt(), a, rs, {==}, sets, start(vs, Ma.Alt(), a, {==}, {==}, h16)), T.sets.stay(Lj.Start(vs), ws, Bo.Bottom.vars(), Ma.Fp(), p, rs, {==}, sets, start(vs, Ma.Fp(), p, {==}, {==}, h17)), f2) : J.Runs(Ma.Op.code(Ma.Op.goto_one{}), ws, u, xs, u)}
      +gx = {Le.knows(g, ws, G.Goes(), 1, rw, {==}, hg) : S.Vars.has(xs, G.Goes(), 1)}
      from.quiet(vs, v, two, xl, xh, yh, m, w, q, k, d, e, a, p, ws, u, long, bef, sets, wr, hm, lm, start(vs, Ma.Sp(), 1, {==}, {==}, h12), T.sets.stay(Lj.Start(vs), ws, Bo.Bottom.vars(), G.Taken(), 0, rs, {==}, sets, start.taken(vs, T.room(vs, long))), T.sets.stay(Lj.Start(vs), ws, Bo.Bottom.vars(), G.Fail(), 0, rs, {==}, sets, start(vs, G.Fail(), 0, {==}, {==}, h13)), T.sets.stay(Lj.Start(vs), ws, Bo.Bottom.vars(), Ma.Code(), J.Goto(), rs, {==}, sets, start(vs, Ma.Code(), J.Goto(), {==}, {==}, h0)), op, gx, quiet(ws)(u)(xs)(sets)((g, ({==}, ({==}, {==}))))(bef)(op)(gx))

def from.law(+vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +xl: U32, +xh: U32, +yh: U32, +m: U32, +w: U32, +q: U32, +k: U32, +d: U32, +e: U32, +a: U32, +p: U32, +long: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +kn: Known(vs, v, two, xl, xh, yh, m, w, q, k, d, e, a, p), +th: There(v, two, xl, m, d), quiet: Quiet(vs, v),
  h: Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, u => J.Runs(G.Before(), Lj.Start(vs), v, ws, u) & J.Sets(Lj.Start(vs), ws, Bo.Bottom.vars()) & J.Writes(v, u, [J.Link.word(two, G.At.mode())], Nil{}) & S.Vars.has(ws, G.KF(), xl) & S.Vars.has(ws, G.Goes(), 1) & S.Vars.has(ws, G.Mode(), Bo.Moved(m)) & S.Link.is(u, two, G.At.mode(), Bo.Moved(m))>>) -> Ended(vs, v, two, xl, xh, yh, m, w, q, k, d, e, a, p):
  match h:
    case Tuple{+ws, Tuple{+u, Tuple{+bef, Tuple{+sets, Tuple{+wr, Tuple{_, Tuple{+hg, Tuple{+hm, +lm}}}}}}}}:
      from.bottom(vs, v, two, xl, xh, yh, m, w, q, k, d, e, a, p, ws, u, long, kn, th, bef, sets, wr, hg, hm, lm, quiet)

# LEMMA
def run(+vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +xl: U32, +xh: U32, +yh: U32, +m: U32, +w: U32, +q: U32, +k: U32, +d: U32, +e: U32, +a: U32, +p: U32, +long: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +kn: Known(vs, v, two, xl, xh, yh, m, w, q, k, d, e, a, p), +th: There(v, two, xl, m, d), +fits: Fits(xh, w, q, k), quiet: Quiet(vs, v)) -> Ended(vs, v, two, xl, xh, yh, m, w, q, k, d, e, a, p):
  match kn th fits:
    case Tuple{+h0, Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, Tuple{+h5, Tuple{+h6, Tuple{+h7, Tuple{+h8, Tuple{+h9, Tuple{+h10, Tuple{+h11, Tuple{+h12, Tuple{+h13, Tuple{+h14, Tuple{+h15, Tuple{+h16, +h17}}}}}}}}}}}}}}}}} Tuple{+rd, Tuple{+lg, Tuple{+lm, _}}} Tuple{+f1, Tuple{+f3, Tuple{+f4, +f5}}}:
      from.law(vs, v, two, xl, xh, yh, m, w, q, k, d, e, a, p, long, kn, th, quiet, Bo.bottom.any()(Lj.Start(vs))(v)(two)(xl)(xh)(yh)(m)(w)(q)(k)(slen(vs, long))(start(vs, Ma.Code(), J.Goto(), {==}, {==}, h0))(start(vs, Ma.XL(), xl, {==}, {==}, h1))(start(vs, Ma.XHi(), xh, {==}, {==}, h2))(start(vs, Ma.YL(), G.Bottom.bytes(), {==}, {==}, h3))(start(vs, Ma.YHi(), yh, {==}, {==}, h4))(start(vs, G.On(), 1, {==}, {==}, h5))(start(vs, G.Mode(), m, {==}, {==}, h6))(start(vs, G.Rel(), Gr.U(Sl.Slice.links(two)), {==}, {==}, h7))(start(vs, G.Join(), 0, {==}, {==}, h8))(start(vs, G.Watch(), w, {==}, {==}, h9))(start(vs, G.Late.var(), q, {==}, {==}, h10))(start(vs, Ma.Left(), k, {==}, {==}, h11))(f4)(f5)(f1)(J.Jump.is_frame(yh))({==})(rd)(lg)(f3)(lm))

# The parts of the jump, one by one
# ---------------------------------

# ws, u: behind Before, and the operation comes next: it goes to the function xl, with KF, and nothing was taken or failed
def Parts(+vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +xl: U32, +xh: U32, +yh: U32, +m: U32, +w: U32, +q: U32, +k: U32, +d: U32, +e: U32, +a: U32, +p: U32) -> Type:
  Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, u => J.Runs(G.Before(), Lj.Start(vs), v, ws, u) & J.Runs(Ma.Op.code(Ma.Op.goto_one{}), ws, u, Le.Puts(Go.Gs(xl, G.Bottom.bytes(), yh, e, a, p), ws), u) & J.Sets(Lj.Start(vs), ws, Bo.Bottom.vars()) & J.Writes(v, u, [J.Link.word(two, G.At.mode())], Nil{}) &
    Gc.And(Gc.And(S.Vars.has(ws, G.KF(), xl), Gc.And(S.Vars.has(ws, G.Goes(), 1), Gc.And(S.Vars.has(ws, G.Taken(), 0), Gc.And(S.Vars.has(ws, G.Fail(), 0), S.Vars.has(ws, Ma.Code(), J.Goto()))))), Gc.And(S.Vars.has(ws, G.Mode(), Bo.Moved(m)), S.Link.is(u, two, G.At.mode(), Bo.Moved(m))))>>

def parts.of(+vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +xl: U32, +xh: U32, +yh: U32, +m: U32, +w: U32, +q: U32, +k: U32, +d: U32, +e: U32, +a: U32, +p: U32, +long: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +kn: Known(vs, v, two, xl, xh, yh, m, w, q, k, d, e, a, p), +th: There(v, two, xl, m, d),
  h: Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, u => J.Runs(G.Before(), Lj.Start(vs), v, ws, u) & J.Sets(Lj.Start(vs), ws, Bo.Bottom.vars()) & J.Writes(v, u, [J.Link.word(two, G.At.mode())], Nil{}) & S.Vars.has(ws, G.KF(), xl) & S.Vars.has(ws, G.Goes(), 1) & S.Vars.has(ws, G.Mode(), Bo.Moved(m)) & S.Link.is(u, two, G.At.mode(), Bo.Moved(m))>>) -> Parts(vs, v, two, xl, xh, yh, m, w, q, k, d, e, a, p):
  match kn th h:
    case Tuple{+h0, Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, Tuple{+h5, Tuple{+h6, Tuple{+h7, Tuple{+h8, Tuple{+h9, Tuple{+h10, Tuple{+h11, Tuple{+h12, Tuple{+h13, Tuple{+h14, Tuple{+h15, Tuple{+h16, +h17}}}}}}}}}}}}}}}}} Tuple{_, Tuple{_, Tuple{_, +f}}} Tuple{+ws, Tuple{+u, Tuple{+bef, Tuple{+sets, Tuple{+wr, Tuple{+hk, Tuple{+hg, Tuple{+hm, +lm}}}}}}}}:
      +rs = {T.room(Lj.Start(vs), slen(vs, long)) : Le.Room(Lj.Start(vs))}
      +lw = {len.sets(Lj.Start(vs), ws, Bo.Bottom.vars(), slen(vs, long), sets) : {List.length(&2, U32, ws) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}}
      +rw = {T.room(ws, lw) : Le.Room(ws)}
      +g = {Go.Gs(xl, G.Bottom.bytes(), yh, e, a, p) : Le.Sets()}
      +f2 = {Equal.trans(Maybe<&2, U32>, Me.Read(u, 3, xl), Me.Read(v, 3, xl), Some{d}, T.stay(v, u, [J.Link.word(two, G.At.mode())], Nil{}, 3, xl, ({==}, {==}), wr), f) : {Me.Read(u, 3, xl) == Some{d} : Maybe<&2, U32>}}
      +op = {Go.goto(ws, xl, G.Bottom.bytes(), yh, d, e, a, p, u, lw, T.sets.stay(Lj.Start(vs), ws, Bo.Bottom.vars(), Ma.XL(), xl, rs, {==}, sets, start(vs, Ma.XL(), xl, {==}, {==}, h1)), T.sets.stay(Lj.Start(vs), ws, Bo.Bottom.vars(), Ma.YL(), G.Bottom.bytes(), rs, {==}, sets, start(vs, Ma.YL(), G.Bottom.bytes(), {==}, {==}, h3)), T.sets.stay(Lj.Start(vs), ws, Bo.Bottom.vars(), Ma.YHi(), yh, rs, {==}, sets, start(vs, Ma.YHi(), yh, {==}, {==}, h4)), T.sets.stay(Lj.Start(vs), ws, Bo.Bottom.vars(), Ma.PD(), d, rs, {==}, sets, start(vs, Ma.PD(), d, {==}, {==}, h14)), T.sets.stay(Lj.Start(vs), ws, Bo.Bottom.vars(), Ma.PE(), e, rs, {==}, sets, start(vs, Ma.PE(), e, {==}, {==}, h15)), T.sets.stay(Lj.Start(vs), ws, Bo.Bottom.vars(), Ma.Alt(), a, rs, {==}, sets, start(vs, Ma.Alt(), a, {==}, {==}, h16)), T.sets.stay(Lj.Start(vs), ws, Bo.Bottom.vars(), Ma.Fp(), p, rs, {==}, sets, start(vs, Ma.Fp(), p, {==}, {==}, h17)), f2) : J.Runs(Ma.Op.code(Ma.Op.goto_one{}), ws, u, xs, u)}
      (ws, (u, (bef, (op, (sets, (wr, ((hk, (hg, (T.sets.stay(Lj.Start(vs), ws, Bo.Bottom.vars(), G.Taken(), 0, rs, {==}, sets, start.taken(vs, T.room(vs, long))), (T.sets.stay(Lj.Start(vs), ws, Bo.Bottom.vars(), G.Fail(), 0, rs, {==}, sets, start(vs, G.Fail(), 0, {==}, {==}, h13)), T.sets.stay(Lj.Start(vs), ws, Bo.Bottom.vars(), Ma.Code(), J.Goto(), rs, {==}, sets, start(vs, Ma.Code(), J.Goto(), {==}, {==}, h0)))))), (hm, lm))))))))

# LEMMA
def parts(+vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +xl: U32, +xh: U32, +yh: U32, +m: U32, +w: U32, +q: U32, +k: U32, +d: U32, +e: U32, +a: U32, +p: U32, +long: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +kn: Known(vs, v, two, xl, xh, yh, m, w, q, k, d, e, a, p), +th: There(v, two, xl, m, d), +fits: Fits(xh, w, q, k)) -> Parts(vs, v, two, xl, xh, yh, m, w, q, k, d, e, a, p):
  match kn th fits:
    case Tuple{+h0, Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, Tuple{+h5, Tuple{+h6, Tuple{+h7, Tuple{+h8, Tuple{+h9, Tuple{+h10, Tuple{+h11, Tuple{+h12, Tuple{+h13, Tuple{+h14, Tuple{+h15, Tuple{+h16, +h17}}}}}}}}}}}}}}}}} Tuple{+rd, Tuple{+lg, Tuple{+lm, _}}} Tuple{+f1, Tuple{+f3, Tuple{+f4, +f5}}}:
      parts.of(vs, v, two, xl, xh, yh, m, w, q, k, d, e, a, p, long, kn, th, Bo.bottom.any()(Lj.Start(vs))(v)(two)(xl)(xh)(yh)(m)(w)(q)(k)(slen(vs, long))(start(vs, Ma.Code(), J.Goto(), {==}, {==}, h0))(start(vs, Ma.XL(), xl, {==}, {==}, h1))(start(vs, Ma.XHi(), xh, {==}, {==}, h2))(start(vs, Ma.YL(), G.Bottom.bytes(), {==}, {==}, h3))(start(vs, Ma.YHi(), yh, {==}, {==}, h4))(start(vs, G.On(), 1, {==}, {==}, h5))(start(vs, G.Mode(), m, {==}, {==}, h6))(start(vs, G.Rel(), Gr.U(Sl.Slice.links(two)), {==}, {==}, h7))(start(vs, G.Join(), 0, {==}, {==}, h8))(start(vs, G.Watch(), w, {==}, {==}, h9))(start(vs, G.Late.var(), q, {==}, {==}, h10))(start(vs, Ma.Left(), k, {==}, {==}, h11))(f4)(f5)(f1)(J.Jump.is_frame(yh))({==})(rd)(lg)(f3)(lm))
