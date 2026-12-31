# The return as the plain machine does it, to its end
# ===================================================
#
# LEMMA value: when the instruction is a return with one value, and the function takes as many words as the instruction says, the plain machine (Ma.Turn of ../../Machine/impl.bend) writes the value into the frame that goes on and
# is at the function. So the lane, whose turn does the same after its own work (./lanes_pops_turn.bend), has the same buffers and the same machine.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_joins.bend as Jo
import ./lanes_pops.bend as Po
import ./lanes_return_run.bend as Rr
import ./lanes_turn_end.bend as Te
import ./lanes_pops_turn.bend as Pt
import ./lanes_plain_goto.bend as Pg

def Vs() -> Data:
  List<&2, U32>

def Same.at(+vs: Vs(), +ws: Vs(), +i: U32) -> Data:
  {Me.At(U32, ws, i, 0) == Me.At(U32, vs, i, 0) : Maybe<&2, U32>}

# the machine goes on at nx, in the frame alt. Its stack and its counter are those of vs
def Moved(+vs: Vs(), +ws: Vs(), +nx: U32, +alt: U32, +fp: U32) -> Data:
  Gc.And(S.Vars.has(ws, Ma.Pc(), nx), Gc.And(S.Vars.has(ws, Ma.Fp(), alt), Gc.And(S.Vars.has(ws, Ma.Alt(), fp), Gc.And(Same.at(vs, ws, Ma.Sp()), Same.at(vs, ws, Ma.Acc())))))

def Valued(+vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +ws: Vs(), +u: Mm.Buffers) -> Data:
  Gc.And({u == St.After(Te.Given(T.D(xs, Ma.Alt()), T.D(xs, Ma.PE()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi())), v) : Mm.Buffers}, Moved(vs, ws, U32.add(T.D(xs, Ma.XL()), 1), T.D(xs, Ma.Alt()), T.D(xs, Ma.Fp())))

def same.sets(+vs: Vs(), +ws: Vs(), +js: Vs(), +i: U32, +r: Le.Room(vs), +oi: Le.Yes(Le.Ok(i)), +no: {Bt.Numbers.has(js, i) == False{} : Bool}, +j: J.Sets(vs, ws, js)) -> Same.at(vs, ws, i):
  +h = {T.held(vs, i, r, oi) : S.Vars.has(vs, i, T.D(vs, i))}
  Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, i, 0), Some{T.D(vs, i)}, Me.At(U32, vs, i, 0), T.sets.stay(vs, ws, js, i, T.D(vs, i), r, no, j, h), Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, i, 0), Some{T.D(vs, i)}, h))

# the operation, whatever the place in the switch is
def op(+xs: Vs(), +v: Mm.Buffers, +xl: U32, +yl: U32, +yh: U32, +p: U32, +e: U32, +alt: U32, +fp: U32, +r: Le.Room(xs), +k: Rr.Asks(xs, xl, yl, yh, p, e, alt, fp), +rd: {Me.Read(v, 3, xl) == Some{p} : Maybe<&2, U32>}) ->
  {R.Run(Ma.Op.code(Ma.Op.goto_one{}), J.Goto(), J.Goto(), xs, v) == Some{Me.St{Le.Puts(Rr.New(xl, yl, yh, e, alt, fp), xs), v}} : R.End()}:
  +self = {Le.selfs(Rr.Us(xl, yl, yh, p, e, alt, fp), xs, k) : {Le.Puts(Rr.Us(xl, yl, yh, p, e, alt, fp), xs) == xs : List<&2, U32>}}
  %self : {R.Run(Ma.Op.code(Ma.Op.goto_one{}), J.Goto(), J.Goto(), _, v) == Some{Me.St{Le.Puts(Rr.New(xl, yl, yh, e, alt, fp), _), v}} : R.End()}
  Rr.run(xs, v, xl, yl, yh, p, e, alt, fp, r, rd)

def Vars() -> Vs():
  List.append(&2, U32, Pt.Head.vars(), List.append(&2, U32, Po.Goto.vars(), Te.End.vars()))

# where the plain machine is after it
def moved(+vs: Vs(), +xs: Vs(), +xl: U32, +yl: U32, +yh: U32, +e: U32, +alt: U32, +fp: U32, +k: U32, +more: Bool, +l: Pt.Long(vs), +lx: Pt.Long(xs), +jx: J.Sets(vs, xs, Pt.Head.vars())) ->
  Moved(vs, Le.Puts(Te.New(more, U32.add(xl, 1), k, alt, e), Le.Puts(Rr.New(xl, yl, yh, e, alt, fp), xs)), U32.add(xl, 1), alt, fp):
  +nw = {Rr.New(xl, yl, yh, e, alt, fp) : Le.Sets()}
  +ys = {Le.Puts(nw, xs) : Vs()}
  +zs = {Le.Puts(Te.New(more, U32.add(xl, 1), k, alt, e), ys) : Vs()}
  +jn = {(nw, ({==}, ({==}, {==}))) : J.Sets(xs, ys, Po.Goto.vars())}
  +je = {Te.sets(more, ys, U32.add(xl, 1), k, alt, e) : J.Sets(ys, zs, Te.End.vars())}
  +ry = {T.room(ys, Jo.long.sets(xs, ys, Po.Goto.vars(), lx, jn)) : Le.Room(ys)}
  +rx = {T.room(xs, lx) : Le.Room(xs)}
  +j = {T.sets.then(vs, xs, zs, Pt.Head.vars(), List.append(&2, U32, Po.Goto.vars(), Te.End.vars()), jx, T.sets.then(xs, ys, zs, Po.Goto.vars(), Te.End.vars(), jn, je)) : J.Sets(vs, zs, Vars())}
  (Pt.placed(more, ys, U32.add(xl, 1), k, alt, e, ry), (T.sets.stay(ys, zs, Te.End.vars(), Ma.Fp(), alt, ry, {==}, je, Le.knows(nw, xs, Ma.Fp(), alt, rx, {==}, {==})), (T.sets.stay(ys, zs, Te.End.vars(), Ma.Alt(), fp, ry, {==}, je, Le.knows(nw, xs, Ma.Alt(), fp, rx, {==}, {==})),
    (same.sets(vs, zs, Vars(), Ma.Sp(), T.room(vs, l), {==}, {==}, j), same.sets(vs, zs, Vars(), Ma.Acc(), T.room(vs, l), {==}, {==}, j)))))

# LEMMA
def run(+vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +xl: U32, +yl: U32, +yh: U32, +p: U32, +e: U32, +alt: U32, +fp: U32, +k: U32, +lx: Pt.Long(xs), +hd: J.Runs(Ks.Turn.head(), vs, v, xs, v), +hc: S.Vars.has(xs, Ma.Code(), J.Goto()), +hk: S.Vars.has(xs, Ma.Left(), k), +as: Rr.Asks(xs, xl, yl, yh, p, e, alt, fp),
  +rd: {Me.Read(v, 3, xl) == Some{p} : Maybe<&2, U32>}, +i1: W.In(v, 0, Te.Spot(alt, e)), +i2: W.In(v, 0, U32.add(Te.Spot(alt, e), 1))) ->
  J.Runs(Ma.Turn(), vs, v, Le.Puts(Te.New(U32.is_ne(k, 0), U32.add(xl, 1), k, alt, e), Le.Puts(Rr.New(xl, yl, yh, e, alt, fp), xs)), St.After(Te.Given(alt, e, yl, yh), v)):
  +nw = {Rr.New(xl, yl, yh, e, alt, fp) : Le.Sets()}
  +ys = {Le.Puts(nw, xs) : Vs()}
  +rx = {T.room(xs, lx) : Le.Room(xs)}
  +jn = {(nw, ({==}, ({==}, {==}))) : J.Sets(xs, ys, Po.Goto.vars())}
  +ry = {T.room(ys, Jo.long.sets(xs, ys, Po.Goto.vars(), lx, jn)) : Le.Room(ys)}
  +fin = {Some{Me.St{Le.Puts(Te.New(U32.is_ne(k, 0), U32.add(xl, 1), k, alt, e), ys), St.After(Te.Given(alt, e, yl, yh), v)}} : R.End()}
  +hv = Po.Goto.vars()
  +all = {(T.sets.stay(xs, ys, hv, Ma.Code(), J.Goto(), rx, {==}, jn, hc), (Le.knows(nw, xs, Ma.Many.var(), 1, rx, {==}, {==}), (Le.knows(nw, xs, Ma.Next(), U32.add(xl, 1), rx, {==}, {==}), (T.sets.stay(xs, ys, hv, Ma.Left(), k, rx, {==}, jn, hk),
    (Le.knows(nw, xs, Ma.To(), alt, rx, {==}, {==}), (Le.knows(nw, xs, Ma.PD(), e, rx, {==}, {==}), (Le.knows(nw, xs, Ma.RL(), yl, rx, {==}, {==}), (Le.knows(nw, xs, Ma.RH(), yh, rx, {==}, {==}), Unit{})))))))) : Le.Has.all(Te.Us(U32.add(xl, 1), k, alt, e, yl, yh), ys)}
  %Equal.sym(Sh.Code, Ma.Turn(), Ks.Seq(Ks.Turn.head(), Ks.Turn.sw()), Ks.turn.split()) : {Me.Code.run(_, 0, 0, 0, vs, v) == fin : R.End()}
  K.trans3(R.End(), R.Run(Ks.Seq(Ks.Turn.head(), Ks.Turn.sw()), 0, 0, vs, v), R.Run(Ks.Turn.sw(), 0, 0, xs, v), R.Then(R.Run(Ma.Op.code(Ma.Op.goto_one{}), J.Goto(), J.Goto(), xs, v), Pg.Tail(), 0, 0), fin, Gt.after(Ks.Turn.sw(), vs, v, xs, v, hd), Pg.chosen(xs, v, hc),
    R.then(o => {o == fin : R.End()}, R.Run(Ma.Op.code(Ma.Op.goto_one{}), J.Goto(), J.Goto(), xs, v), Pg.Tail(), 0, 0, ys, v, op(xs, v, xl, yl, yh, p, e, alt, fp, rx, as, rd), Te.ends(U32.is_ne(k, 0), ys, v, U32.add(xl, 1), k, alt, e, yl, yh, ry, all, i1, i2, {==})))

# LEMMA: what the plain machine came to, from a run that has an end
def value(+vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +ws: Vs(), +u: Mm.Buffers, +two: Nat, +l: Pt.Long(vs), +hd: J.Runs(Ks.Turn.head(), vs, v, xs, v), +jx: J.Sets(vs, xs, Pt.Head.vars()), +hc: S.Vars.has(xs, Ma.Code(), J.Goto()), +su: Pg.Sure(v, T.D(xs, Ma.XL()), T.D(xs, Ma.PD())), sl: Pt.Slot(v, two, T.D(xs, Ma.Alt()), T.D(xs, Ma.PE())), +pl: J.Runs(Ma.Turn(), vs, v, ws, u)) -> Valued(vs, v, xs, ws, u):
  (_, (_, (+i1, +i2))) = sl
  +xl = T.D(xs, Ma.XL())
  +yl = T.D(xs, Ma.YL())
  +yh = T.D(xs, Ma.YHi())
  +e = T.D(xs, Ma.PE())
  +alt = T.D(xs, Ma.Alt())
  +fp = T.D(xs, Ma.Fp())
  +k = T.D(xs, Ma.Left())
  +lx = {Jo.long.sets(vs, xs, Pt.Head.vars(), l, jx) : Pt.Long(xs)}
  +r = {T.room(xs, lx) : Le.Room(xs)}
  +zs = {Le.Puts(Te.New(U32.is_ne(k, 0), U32.add(xl, 1), k, alt, e), Le.Puts(Rr.New(xl, yl, yh, e, alt, fp), xs)) : Vs()}
  +w = {St.After(Te.Given(alt, e, yl, yh), v) : Mm.Buffers}
  +as = {(T.held(xs, Ma.XL(), r, {==}), (T.held(xs, Ma.YL(), r, {==}), (T.held(xs, Ma.YHi(), r, {==}), (T.held(xs, Ma.PD(), r, {==}), (T.held(xs, Ma.PE(), r, {==}), (T.held(xs, Ma.Alt(), r, {==}), (T.held(xs, Ma.Fp(), r, {==}), Unit{}))))))) : Rr.Asks(xs, xl, yl, yh, T.D(xs, Ma.PD()), e, alt, fp)}
  +q = {K.some.inj(Me.St, Me.St{zs, w}, Me.St{ws, u}, Equal.trans(R.End(), Some{Me.St{zs, w}}, Me.Code.run(Ma.Turn(), 0, 0, 0, vs, v), Some{Me.St{ws, u}}, Equal.sym(R.End(), Me.Code.run(Ma.Turn(), 0, 0, 0, vs, v), Some{Me.St{zs, w}}, run(vs, v, xs, xl, yl, yh, T.D(xs, Ma.PD()), e, alt, fp, k, lx, hd, hc, T.held(xs, Ma.Left(), r, {==}), as, su, i1, i2)), pl)) : {Me.St{zs, w} == Me.St{ws, u} : Me.St}}
  %Equal.cong(Me.St, Vs(), x => C.St.vs(x), Me.St{zs, w}, Me.St{ws, u}, q) : Valued(vs, v, xs, _, u)
  (Equal.sym(Mm.Buffers, w, u, Equal.cong(Me.St, Mm.Buffers, x => C.St.bs(x), Me.St{zs, w}, Me.St{ws, u}, q)), moved(vs, xs, xl, yl, yh, e, alt, fp, k, U32.is_ne(k, 0), l, lx, jx))

# The lane and the plain machine
# ------------------------------

# they have the same buffers and the same machine
def Same.turn(+ws0: Vs(), +v0: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers) -> Data:
  Gc.And({w == v0 : Mm.Buffers}, Gc.And(Same.at(ws0, ws, Ma.Pc()), Gc.And(Same.at(ws0, ws, Ma.Fp()), Gc.And(Same.at(ws0, ws, Ma.Alt()), Gc.And(Same.at(ws0, ws, Ma.Sp()), Same.at(ws0, ws, Ma.Acc()))))))

def no.words(cs: St.Stores(), +v: Mm.Buffers, +w0: Mm.Buffers, e: {w0 == St.After(cs, v) : Mm.Buffers}, h: J.Stores.in(cs, Nil{}, Nil{})) -> {w0 == v : Mm.Buffers}:
  match cs h:
    case Nil{} _:
      e
    case Con{St.Store{+b, +i, +x}, rest} Tuple{a, _}:
      match a:
        case Inl{Tuple{_, no}}:
          Empty.absurd({w0 == v : Mm.Buffers}, no)
        case Inr{Tuple{_, no}}:
          Empty.absurd({w0 == v : Mm.Buffers}, no)

def gave.same(+v: Mm.Buffers, +w: Mm.Buffers, +alt: U32, +e: U32, +yl: U32, +yh: U32, h: Pt.Gave(v, w, Nil{}, alt, e, yl, yh)) -> {w == St.After(Te.Given(alt, e, yl, yh), v) : Mm.Buffers}:
  match h:
    case Tuple{+w0, Tuple{Tuple{+cs, Tuple{+a, Tuple{_, b}}}, c}}:
      %no.words(cs, v, w0, a, b) : {w == St.After(Te.Given(alt, e, yl, yh), _) : Mm.Buffers}
      c

def both(+vs: Vs(), +ws: Vs(), +i: U32, +x: U32, a: S.Vars.has(vs, i, x), b: S.Vars.has(ws, i, x)) -> Same.at(vs, ws, i):
  Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, i, 0), Some{x}, Me.At(U32, vs, i, 0), b, Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, i, 0), Some{x}, a))

def other(+vs: Vs(), +us: Vs(), +ws: Vs(), +i: U32, a: Same.at(vs, us, i), b: Same.at(vs, ws, i)) -> Same.at(us, ws, i):
  Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, i, 0), Me.At(U32, vs, i, 0), Me.At(U32, us, i, 0), b, Equal.sym(Maybe<&2, U32>, Me.At(U32, us, i, 0), Me.At(U32, vs, i, 0), a))

# LEMMA. js: what the turn of the lane sets
def same.turn(+vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +ws0: Vs(), +v0: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +js: Vs(), +l: Pt.Long(vs), a: Valued(vs, v, xs, ws0, v0), g: Pt.Gave(v, w, Nil{}, T.D(xs, Ma.Alt()), T.D(xs, Ma.PE()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi())), +j: J.Sets(vs, ws, js), +n1: {Bt.Numbers.has(js, Ma.Sp()) == False{} : Bool}, +n2: {Bt.Numbers.has(js, Ma.Acc()) == False{} : Bool},
  h: Gc.And(S.Vars.has(ws, Ma.Pc(), U32.add(T.D(xs, Ma.XL()), 1)), Gc.And(S.Vars.has(ws, Ma.Fp(), T.D(xs, Ma.Alt())), S.Vars.has(ws, Ma.Alt(), T.D(xs, Ma.Fp()))))) -> Same.turn(ws0, v0, ws, w):
  (b, (p1, (p2, (p3, (p4, p5))))) = a
  (q1, (q2, q3)) = h
  +e = {St.After(Te.Given(T.D(xs, Ma.Alt()), T.D(xs, Ma.PE()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi())), v) : Mm.Buffers}
  +r = {T.room(vs, l) : Le.Room(vs)}
  (Equal.trans(Mm.Buffers, w, e, v0, gave.same(v, w, T.D(xs, Ma.Alt()), T.D(xs, Ma.PE()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), g), Equal.sym(Mm.Buffers, v0, e, b)), (both(ws0, ws, Ma.Pc(), U32.add(T.D(xs, Ma.XL()), 1), p1, q1), (both(ws0, ws, Ma.Fp(), T.D(xs, Ma.Alt()), p2, q2), (both(ws0, ws, Ma.Alt(), T.D(xs, Ma.Fp()), p3, q3),
    (other(vs, ws0, ws, Ma.Sp(), p4, same.sets(vs, ws, js, Ma.Sp(), r, {==}, n1, j)), other(vs, ws0, ws, Ma.Acc(), p5, same.sets(vs, ws, js, Ma.Acc(), r, {==}, n2, j)))))))

def cpu.at(+vs: Vs(), +ws: Vs(), +i: U32, +x: U32, e: Same.at(vs, ws, i), h: S.Vars.has(vs, i, x)) -> S.Vars.has(ws, i, x):
  Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, i, 0), Me.At(U32, vs, i, 0), Some{x}, e, h)

# LEMMA
def cpu(z: S.Cpu, +ws0: Vs(), +v0: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, h: Same.turn(ws0, v0, ws, w), c: S.Vars.cpu(ws0, z)) -> S.Vars.cpu(ws, z):
  match z h c:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{_, Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, a5}}}}} Tuple{b1, Tuple{b2, Tuple{b3, Tuple{b4, b5}}}}:
      (cpu.at(ws0, ws, Ma.Pc(), pc, a1, b1), (cpu.at(ws0, ws, Ma.Fp(), fp, a2, b2), (cpu.at(ws0, ws, Ma.Alt(), alt, a3, b3), (cpu.at(ws0, ws, Ma.Sp(), sp, a4, b4), cpu.at(ws0, ws, Ma.Acc(), acc, a5, b5)))))
