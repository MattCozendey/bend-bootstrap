# The kind of a lane at a mark
# ============================
#
# The head of the turn runs on the slice of the lane, and the instruction there only goes on and has a mark. Then the kind of the pass is bulk, or the pass fails. LEMMA bulk.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as Ha
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/work_away_end.bend as We
import ../../Machine/proofs/group_quits.bend as Qu
import ../../Machine/proofs/touched.bend as To
import ../../Shader/proofs/exp.bend as X
import ./lanes_learn_begins.bend as Lb
import ../../Machine/proofs/wait.bend as Wt
import ../../../shared/word.bend as Wd
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/operand.bend as O
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_lane.bend as L
import ./lanes_on_view.bend as V
import ./lanes_asks_plain.bend as Ap
import ./lane_group.bend as Lg
import ./lanes_turn_last.bend as Tl
import ./lanes_inside_mute.bend as Mu
import ./lanes_inside_turned.bend as Td
import ./lanes_inside_quit.bend as Qi

def Vs() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def skip(b: Bool, +a: L.Deed, +c: L.Deed, +d: L.Deed, y: No(b), h: {c == d : L.Deed}) -> {L.Deed.pick(b, a, c) == d : L.Deed}:
  match b:
    case True{}:
      K.ft({a == d : L.Deed}, y)
    case False{}:
      h

def take(b: Bool, +a: L.Deed, +c: L.Deed, y: Yes(b)) -> {L.Deed.pick(b, a, c) == a : L.Deed}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ff({c == a : L.Deed}, y)

def and.in(a: Bool, +b: Bool, h: Yes(a), k: Yes(b)) -> Yes(a && b):
  match a:
    case True{}:
      k
    case False{}:
      K.ff(Yes(False{}), h)

# what the word of the code is, with a mark
def Flagged() -> Sh.Exp:
  Ma.Shr(G.V(Ma.Code()), 7)

def Is.flagged(+us: Vs(), +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, z => Gc.And(R.Is(Flagged(), us, v, z), Yes(U32.is_ne(z, 0))))

def op.bulk(+n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Mu.Ctx(us, v, bs, start, size, w), +a: R.Is(Mu.Num(), us, v, Ma.Op.number(Ma.Op.go{})), f: Is.flagged(us, v)) -> {L.Deed.op(n, Me.St{us, bs}) == L.Deed.bulk{} : L.Deed}:
  (+z, f1) = f
  (+hz, +ne) = f1
  +x = {Me.St{us, bs} : Me.St}
  +k = Ma.Op.number(Ma.Op.go{})
  skip(L.Is(L.Op.exp(Ma.Op.jump_one{}), n, x), L.Deed.marked(n, L.From(L.Does(G.Group.op(Ma.Op.jump_one{}), n, x), x)), Mu.R1(n, x), L.Deed.bulk{}, Mu.is.op(Ma.Op.jump_one{}, k, False{}, n, us, v, bs, start, size, w, c, a, {==}, {==}),
    skip(L.Is(L.Op.exp(Ma.Op.jump_two{}), n, x), L.Deed.marked(n, L.From(L.Does(G.Group.op(Ma.Op.jump_two{}), n, x), x)), Mu.R2(n, x), L.Deed.bulk{}, Mu.is.op(Ma.Op.jump_two{}, k, False{}, n, us, v, bs, start, size, w, c, a, {==}, {==}),
      skip(L.Is(L.Op.exp(Ma.Op.goto_one{}), n, x), L.Deed.marked(n, L.From(L.Does(G.Group.op(Ma.Op.goto_one{}), n, x), x)), Mu.R3(n, x), L.Deed.bulk{}, Mu.is.op(Ma.Op.goto_one{}, k, False{}, n, us, v, bs, start, size, w, c, a, {==}, {==}),
        skip(L.Is(L.Op.exp(Ma.Op.new{}), n, x) && L.Is(G.IsFrame(Ma.YH()), n, x), L.Deed.pushes{}, Mu.R4(n, x), L.Deed.bulk{}, Mu.no.and(L.Is(L.Op.exp(Ma.Op.new{}), n, x), L.Is(G.IsFrame(Ma.YH()), n, x), Mu.is.op(Ma.Op.new{}, k, False{}, n, us, v, bs, start, size, w, c, a, {==}, {==})),
          take(L.Is(L.Op.exp(Ma.Op.go{}), n, x) && L.Is(Flagged(), n, x), L.Deed.bulk{}, Mu.R5(n, x), and.in(L.Is(L.Op.exp(Ma.Op.go{}), n, x), L.Is(Flagged(), n, x), Mu.is.op(Ma.Op.go{}, k, True{}, n, us, v, bs, start, size, w, c, a, {==}, {==}),
            Equal.trans(Bool, L.Is(Flagged(), n, x), U32.is_ne(z, 0), True{}, Mu.says.is(Flagged(), z, n, us, v, bs, start, size, w, c, {==}, hz), ne)))))))

def flagged(+xs: Vs(), +more: Vs(), +v: Mm.Buffers, f: Is.flagged(xs, v)) -> Is.flagged(Gt.Lane.vars(xs, more), v):
  (+z, f1) = f
  (+hz, +ne) = f1
  (z, (Gt.wide.exp(Flagged(), xs, more, v, z, hz), ne))

# as ctx of ./lanes_inside_quit.bend, for the buffers b1 that the lane has
def ctx(+n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +me: U32, +xs: Vs(), +y: Mm.Buffers, +b1: Mm.Buffers, la: Qi.Lane(vm, more, v, bs, start, size, w, me), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, y), +e: {L.Does(L.Fetch.code(), n, Me.St{Gt.Lane.vars(vm, more), bs}) == Some{Me.St{Gt.Lane.vars(xs, more), b1}} : Maybe<&2, Me.St>}, +s1: V.Sees(Gt.Lane.vars(xs, more), y, b1, start, size)) -> Mu.Ctx(Gt.Lane.vars(xs, more), y, b1, start, size, w):
  match la:
    case Tuple{Tuple{+se, +l}, Tuple{+full, Tuple{Tuple{Tuple{+g0, _}, Tuple{_, +hw}}, _}}}:
      +x = {Me.St{Gt.Lane.vars(vm, more), bs} : Me.St}
      +us = Gt.Lane.vars(xs, more)
      +f1 = Gt.wide.full(Ks.Turn.head(), 0, 0, vm, v, xs, y, {==}, full, h)
      ((s1, (%V.from(L.Fetch.code(), n, x, Me.St{us, b1}, x, e) : Tl.Long(_); Tl.len(L.Fetch.code(), n, x, l))), (Gt.own(xs, more, G.Goes(), 0, f1, {==}, g0), Gt.own(xs, more, G.Vars(), w, f1, {==}, hw)))

def ran.bulk(+n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +me: U32, +xs: Vs(), +y: Mm.Buffers, +la: Qi.Lane(vm, more, v, bs, start, size, w, me), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, y), +a: R.Is(Mu.Num(), xs, y, Ma.Op.number(Ma.Op.go{})), +f: Is.flagged(xs, y), e: V.Ended(L.Fetch.code(), n, Gt.Lane.vars(vm, more), bs, Gt.Lane.vars(xs, more), y, start, size)) -> {L.Deed.ran(n, L.Does(L.Fetch.code(), n, Me.St{Gt.Lane.vars(vm, more), bs})) == L.Deed.bulk{} : L.Deed}:
  (+b1, +e1) = e
  (+e2, +s1) = e1
  +us = Gt.Lane.vars(xs, more)
  %Equal.sym(Maybe<&2, Me.St>, L.Does(L.Fetch.code(), n, Me.St{Gt.Lane.vars(vm, more), bs}), Some{Me.St{us, b1}}, e2) : {L.Deed.ran(n, _) == L.Deed.bulk{} : L.Deed}
  op.bulk(n, us, y, b1, start, size, w, ctx(n, vm, more, v, bs, start, size, w, me, xs, y, b1, la, h, e2, s1), Gt.wide.exp(Mu.Num(), xs, more, y, Ma.Op.number(Ma.Op.go{}), a), flagged(xs, more, y, f))

# LEMMA
def bulk(+n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +me: U32, +xs: Vs(), +y: Mm.Buffers, +la: Qi.Lane(vm, more, v, bs, start, size, w, me), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, y), +a: R.Is(Mu.Num(), xs, y, Ma.Op.number(Ma.Op.go{})), +f: Is.flagged(xs, y), +mu: Qi.Goes(L.Deed.of(n, Me.St{Gt.Lane.vars(vm, more), bs}))) -> {L.Deed.of(n, Me.St{Gt.Lane.vars(vm, more), bs}) == L.Deed.bulk{} : L.Deed}:
  ((+se, _), (+full, _)) = la
  +x = {Me.St{Gt.Lane.vars(vm, more), bs} : Me.St}
  skip(L.Is(G.V(G.Fail()), n, L.From(L.Does(G.Group.pass(), n, x), x)), L.Deed.fails{}, L.Deed.ran(n, L.Does(L.Fetch.code(), n, x)), L.Deed.bulk{}, Qi.sure(L.Is(G.V(G.Fail()), n, L.From(L.Does(G.Group.pass(), n, x), x)), L.Deed.ran(n, L.Does(L.Fetch.code(), n, x)), mu),
    ran.bulk(n, vm, more, v, bs, start, size, w, me, xs, y, la, h, a, f, V.does(L.Fetch.code(), n, Gt.Lane.vars(vm, more), v, bs, Gt.Lane.vars(xs, more), y, start, size, {==}, se, Gt.wide.run(Ks.Turn.head(), 0, 0, vm, more, v, xs, y, {==}, full, h))))
