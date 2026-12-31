# The steps of a pass with a jump, for each of the three jumps
# ============================================================
#
# ./lanes_pass_behind.bend asks for the four parts of the turn on the slice. LEMMA steps: they follow from the four runs on what the lane sees: the head, the operation with its mark, Before (it may write), and the operation again.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/passes.bend as Pa
import ../../../../Shared/proofs/u32.bend as U
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_last_jump.bend as Lj
import ./lanes_pops_turn.bend as Pt
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_pass_behind.bend as Bh
import ./lanes_on_view.bend as V

# c is the code of the jump o
def Codes(o: Bh.Jump, +c: U32) -> Data:
  match o:
    case Bh.Jump.goto{}:
      {c == J.Goto() : U32}
    case p:
      {U32.and(c, 127) == Bh.Number(p) : U32}

def number(o: Bh.Jump, +c: U32, h: Codes(o, c)) -> {U32.and(c, 127) == Bh.Number(o) : U32}:
  match o h:
    case Bh.Jump.one{} h0:
      h0
    case Bh.Jump.two{} h0:
      h0
    case Bh.Jump.goto{} h0:
      %Equal.sym(U32, c, J.Goto(), h0) : {U32.and(_, 127) == Bh.Number(Bh.Jump.goto{}) : U32}
      {==}

# the other two are no goto
def far.if(b: Bool, +c: U32, +k: U32, +e: {U32.is_eq(c, J.Goto()) == b : Bool}, +no: {U32.is_eq(U32.and(J.Goto(), 127), k) == False{} : Bool}, +h: {U32.is_eq(U32.and(c, 127), k) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Equal.trans(Bool, True{}, U32.is_eq(U32.and(c, 127), k), False{}, Equal.sym(Bool, U32.is_eq(U32.and(c, 127), k), True{}, h), (%Equal.sym(U32, c, J.Goto(), U.u32.eq(c, J.Goto(), e)) : {U32.is_eq(U32.and(_, 127), k) == False{} : Bool}; no))
    case False{}:
      {==}

def is.number(+c: U32, +k: U32, +kk: {U32.is_eq(k, k) == True{} : Bool}, h: {U32.and(c, 127) == k : U32}) -> {U32.is_eq(U32.and(c, 127), k) == True{} : Bool}:
  %Equal.sym(U32, U32.and(c, 127), k, h) : {U32.is_eq(_, k) == True{} : Bool}
  kk

def local(o: Bh.Jump) -> {Sc.Code.is_local(Bh.Op(o)) == True{} : Bool}:
  match o:
    case Bh.Jump.one{}:
      {==}
    case Bh.Jump.two{}:
      {==}
    case Bh.Jump.goto{}:
      {==}

# The parts, on what the lane sees
# --------------------------------

def before.run(+y0: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +sp: S.Vars.has(Lj.Start(y0), Ma.Sp(), 1), +bef: J.Runs(G.Before(), Lj.Start(y0), v, ws, u)) -> J.Runs(L.Before.code(), y0, v, ws, u):
  Lj.when.yes(G.Safe(), G.Before(), Ma.End(), Lj.Start(y0), v, 1, ws, u, R.bin(Sh.Bin.eq{}, G.V(Ma.Sp()), G.K(1), Lj.Start(y0), v, 1, 1, 1, sp, {==}, {==}), {==}, bef)

def Else() -> Sh.Code:
  Sh.Code.if{L.Op.exp(Ma.Op.jump_one{}), Ma.Op.code(Ma.Op.jump_one{}), Ma.Op.code(Ma.Op.jump_two{}), Ma.End()}

def is.goto(+ws: List<&2, U32>, +u: Mm.Buffers, +c: U32, +hc: S.Vars.has(ws, Ma.Code(), c)) -> R.Is(G.Op.is(Ma.Op.goto_one{}), ws, u, Me.Bit(U32.is_eq(c, J.Goto()))):
  R.bin(Sh.Bin.eq{}, G.V(Ma.Code()), G.K(J.Goto()), ws, u, c, J.Goto(), Me.Bit(U32.is_eq(c, J.Goto())), hc, {==}, {==})

def is.op(+ws: List<&2, U32>, +u: Mm.Buffers, +c: U32, +k: U32, +hc: S.Vars.has(ws, Ma.Code(), c)) -> R.Is(Ma.Eq(Ma.And(G.V(Ma.Code()), G.K(127)), G.K(k)), ws, u, Me.Bit(U32.is_eq(U32.and(c, 127), k))):
  R.bin(Sh.Bin.eq{}, Ma.And(G.V(Ma.Code()), G.K(127)), G.K(k), ws, u, U32.and(c, 127), k, Me.Bit(U32.is_eq(U32.and(c, 127), k)), R.bin(Sh.Bin.and{}, G.V(Ma.Code()), G.K(127), ws, u, c, 127, U32.and(c, 127), hc, {==}, {==}), {==}, {==})

def bit(+b: Bool, +d: Bool, e: {b == d : Bool}, h: {U32.is_ne(Me.Bit(d), 0) == d : Bool}) -> {U32.is_ne(Me.Bit(b), 0) == d : Bool}:
  %Equal.sym(Bool, b, d, e) : {U32.is_ne(Me.Bit(_), 0) == d : Bool}
  h

def no.goto(+ws: List<&2, U32>, +u: Mm.Buffers, +ps: List<&2, U32>, +c: U32, +k: U32, +hc: S.Vars.has(ws, Ma.Code(), c), +no: {U32.is_eq(U32.and(J.Goto(), 127), k) == False{} : Bool}, +h: {U32.is_eq(U32.and(c, 127), k) == True{} : Bool}, run: J.Runs(Else(), ws, u, ps, u)) ->
  J.Runs(Sh.Code.if{G.Op.is(Ma.Op.goto_one{}), Ma.Op.code(Ma.Op.goto_one{}), Else(), Ma.End()}, ws, u, ps, u):
  Lj.when.no(G.Op.is(Ma.Op.goto_one{}), Ma.Op.code(Ma.Op.goto_one{}), Else(), ws, u, Me.Bit(U32.is_eq(c, J.Goto())), ps, u, is.goto(ws, u, c, hc), bit(U32.is_eq(c, J.Goto()), False{}, far.if(U32.is_eq(c, J.Goto()), c, k, {==}, no, h), {==}), run)

def which.op(o: Bh.Jump, +ws: List<&2, U32>, +u: Mm.Buffers, +ps: List<&2, U32>, +c: U32, +hc: S.Vars.has(ws, Ma.Code(), c), +co: Codes(o, c), op: J.Runs(Ma.Op.code(Bh.Jump.op(o)), ws, u, ps, u)) ->
  J.Runs(Sh.Code.if{G.Op.is(Ma.Op.goto_one{}), Ma.Op.code(Ma.Op.goto_one{}), Else(), Ma.End()}, ws, u, ps, u):
  match o co op:
    case Bh.Jump.one{} +co0 op0:
      +k = {Bh.Number(Bh.Jump.one{}) : U32}
      +h = {is.number(c, k, {==}, co0) : {U32.is_eq(U32.and(c, 127), k) == True{} : Bool}}
      no.goto(ws, u, ps, c, k, hc, {==}, h, Lj.when.yes(L.Op.exp(Ma.Op.jump_one{}), Ma.Op.code(Ma.Op.jump_one{}), Ma.Op.code(Ma.Op.jump_two{}), ws, u, Me.Bit(U32.is_eq(U32.and(c, 127), k)), ps, u, is.op(ws, u, c, k, hc), bit(U32.is_eq(U32.and(c, 127), k), True{}, h, {==}), op0))
    case Bh.Jump.two{} +co0 op0:
      +k = {Bh.Number(Bh.Jump.two{}) : U32}
      +one = {Bh.Number(Bh.Jump.one{}) : U32}
      no.goto(ws, u, ps, c, k, hc, {==}, is.number(c, k, {==}, co0), Lj.when.no(L.Op.exp(Ma.Op.jump_one{}), Ma.Op.code(Ma.Op.jump_one{}), Ma.Op.code(Ma.Op.jump_two{}), ws, u, Me.Bit(U32.is_eq(U32.and(c, 127), one)), ps, u, is.op(ws, u, c, one, hc),
        (%Equal.sym(U32, U32.and(c, 127), k, co0) : {U32.is_ne(Me.Bit(U32.is_eq(_, one)), 0) == False{} : Bool}; {==}), op0))
    case Bh.Jump.goto{} +co0 op0:
      Lj.when.yes(G.Op.is(Ma.Op.goto_one{}), Ma.Op.code(Ma.Op.goto_one{}), Else(), ws, u, Me.Bit(U32.is_eq(c, J.Goto())), ps, u, is.goto(ws, u, c, hc), (%Equal.sym(U32, c, J.Goto(), co0) : {U32.is_ne(Me.Bit(U32.is_eq(_, J.Goto())), 0) == True{} : Bool}; {==}), op0)

def op.run(+o: Bh.Jump, +ws: List<&2, U32>, +u: Mm.Buffers, +ps: List<&2, U32>, +c: U32, +ht: S.Vars.has(ws, G.Taken(), 0), +hf: S.Vars.has(ws, G.Fail(), 0), +hc: S.Vars.has(ws, Ma.Code(), c), +co: Codes(o, c), +op: J.Runs(Ma.Op.code(Bh.Jump.op(o)), ws, u, ps, u)) -> J.Runs(L.Op.code(), ws, u, ps, u):
  Lj.when.yes(Ma.Eq(G.Changed(), G.K(0)), Bh.Does.op(), Ma.End(), ws, u, 1, ps, u, R.bin(Sh.Bin.eq{}, G.Changed(), G.K(0), ws, u, 0, 0, 1, R.bin(Sh.Bin.or{}, G.V(G.Taken()), G.V(G.Fail()), ws, u, 0, 0, 0, ht, hf, {==}), {==}, {==}), {==}, which.op(o, ws, u, ps, c, hc, co, op))

# On the slice
# ------------

def which(+o: Bh.Jump, +n: U32, +xs: List<&2, U32>, +b: Mm.Buffers, +c: U32, +hc: S.Vars.has(xs, Ma.Code(), c), +co: Codes(o, c)) -> {Me.Exp.eval(Bh.Which(), n, xs, b) == Some{Bh.Number(o)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, xs, Ma.Code(), 0), Some{c}, hc) : {Maybe.bind(&2, U32, U32, _, x => Me.Bin.eval(Sh.Bin.and{}, x, 127)) == Some{Bh.Number(o)} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.and(c, 127), Bh.Number(o), number(o, c, co))

def unchanged(+n: U32, +ws: List<&2, U32>, +b: Mm.Buffers, +ht: S.Vars.has(ws, G.Taken(), 0), +hf: S.Vars.has(ws, G.Fail(), 0)) -> {Me.Exp.eval(Bh.Quiet(), n, ws, b) == Some{1} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, G.Taken(), 0), Some{0}, ht) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, x => Maybe.bind(&2, U32, U32, Me.At(U32, ws, G.Fail(), 0), y => Me.Bin.eval(Sh.Bin.or{}, x, y))), x => Me.Bin.eval(Sh.Bin.eq{}, x, 0)) == Some{1} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, G.Fail(), 0), Some{0}, hf) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, y => Me.Bin.eval(Sh.Bin.or{}, 0, y)), x => Me.Bin.eval(Sh.Bin.eq{}, x, 0)) == Some{1} : Maybe<&2, U32>}
  {==}

# x: where the pass begins; ps, u: what the lane sees behind the operation, where its slice is in b4
def Stepped(+n: U32, +x: Me.St, +ps: List<&2, U32>, +u: Mm.Buffers, +start: U32, +size: Nat) -> Data:
  Hp.Ex(Mm.Buffers, b4 => Gc.And(Gc.And({Lc.Behind(n, x) == Me.St{ps, b4} : Me.St}, {L.Run(Pa.Pass(), n, x) == L.Does(Lc.After.code(), n, Lc.Behind(n, x)) : Maybe<&2, Me.St>}), V.Sees(ps, u, b4, start, size)))

# What the owner of a jump shows: vs, v before the turn, xs after the head, g: the mark, ws, u after Before, ps after the operation
def Four(+o: Bh.Jump, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +c: U32, +g: U32, +a: U32, +ws: List<&2, U32>, +u: Mm.Buffers, +ps: List<&2, U32>) -> Data:
  Gc.And(Gc.And(J.Runs(Ks.Turn.head(), vs, v, xs, v), Gc.And(J.Runs(Bh.Op(o), xs, v, Pt.On(xs, g), v), Gc.And(J.Runs(G.Before(), Lj.Start(Pt.On(xs, g)), v, ws, u), J.Runs(Ma.Op.code(Bh.Jump.op(o)), ws, u, ps, u)))),
    Gc.And(Gc.And(S.Vars.has(vs, G.Stage(), 0), Gc.And(S.Vars.has(xs, Ma.Code(), c), Codes(o, c))),
      Gc.And(Gc.And({U32.is_ne(g, 0) == True{} : Bool}, Gc.And(S.Vars.has(Pt.On(xs, g), G.Goes(), g), Gc.And(S.Vars.has(Pt.On(xs, g), G.Again(), a), S.Vars.has(Lj.Start(Pt.On(xs, g)), Ma.Sp(), 1)))),
        Gc.And(S.Vars.has(ws, G.Taken(), 0), Gc.And(S.Vars.has(ws, G.Fail(), 0), S.Vars.has(ws, Ma.Code(), c))))))

def Codes.in(+o: Bh.Jump, +vs: List<&2, U32>, +xs: List<&2, U32>, +c: U32, +g: U32, +a: U32, +ws: List<&2, U32>) -> Data:
  Gc.And(Gc.And(S.Vars.has(vs, G.Stage(), 0), Gc.And(S.Vars.has(xs, Ma.Code(), c), Codes(o, c))), Gc.And(Gc.And({U32.is_ne(g, 0) == True{} : Bool}, Gc.And(S.Vars.has(Pt.On(xs, g), G.Goes(), g), S.Vars.has(Pt.On(xs, g), G.Again(), a))), Gc.And(S.Vars.has(ws, G.Taken(), 0), S.Vars.has(ws, G.Fail(), 0))))

def join(+o: Bh.Jump, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +xs: List<&2, U32>, +c: U32, +g: U32, +a: U32, +ws: List<&2, U32>, +u: Mm.Buffers, +ps: List<&2, U32>, +start: U32, +size: Nat, +lx: Pt.Long(xs), +b1: Mm.Buffers, +b2: Mm.Buffers, +b3: Mm.Buffers, +r1: {L.Does(L.Fetch.code(), n, Me.St{vs, bs}) == Some{Me.St{xs, b1}} : Maybe<&2, Me.St>}, +r2: {L.Does(Bh.Op(o), n, Me.St{xs, b1}) == Some{Me.St{Pt.On(xs, g), b2}} : Maybe<&2, Me.St>},
  +r3: {L.Does(L.Before.code(), n, Me.St{Pt.On(xs, g), b2}) == Some{Me.St{ws, b3}} : Maybe<&2, Me.St>}, k: Codes.in(o, vs, xs, c, g, a, ws), h: V.Ended(L.Op.code(), n, ws, b3, ps, u, start, size)) -> Stepped(n, Me.St{vs, bs}, ps, u, start, size):
  match k h:
    case Tuple{Tuple{+st, Tuple{+hc, +co}}, Tuple{Tuple{+gn, Tuple{+hg, +ha}}, Tuple{+ht, +hf}}} Tuple{+b4, Tuple{+r4, +s4}}:
      +x = {Me.St{vs, bs} : Me.St}
      +x1 = {Me.St{xs, b1} : Me.St}
      +x2 = {Me.St{Pt.On(xs, g), b2} : Me.St}
      +x3 = {Me.St{ws, b3} : Me.St}
      +x4 = {Me.St{ps, b4} : Me.St}
      +j = {((r1, (r2, (r3, r4))), ((st, which(o, n, xs, b1, c, hc, co)), ((g, (hg, gn)), ((a, ha), unchanged(n, ws, b3, ht, hf))))) : Bh.Steps(o, n, x, x1, x2, x3, x4)}
      (b4, ((Bh.is.behind(o, n, x, x1, x2, x3, x4, lx, j), Bh.behind(o, n, x, x1, x2, x3, x4, lx, j)), s4))

def three(+o: Bh.Jump, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +xs: List<&2, U32>, +c: U32, +g: U32, +a: U32, +ws: List<&2, U32>, +u: Mm.Buffers, +ps: List<&2, U32>, +start: U32, +size: Nat, +lx: Pt.Long(xs), +b1: Mm.Buffers, +b2: Mm.Buffers, +r1: {L.Does(L.Fetch.code(), n, Me.St{vs, bs}) == Some{Me.St{xs, b1}} : Maybe<&2, Me.St>}, +r2: {L.Does(Bh.Op(o), n, Me.St{xs, b1}) == Some{Me.St{Pt.On(xs, g), b2}} : Maybe<&2, Me.St>},
  k: Codes.in(o, vs, xs, c, g, a, ws), +op: J.Runs(L.Op.code(), ws, u, ps, u), h: V.Ended(L.Before.code(), n, Pt.On(xs, g), b2, ws, u, start, size)) -> Stepped(n, Me.St{vs, bs}, ps, u, start, size):
  (+b3, (+r3, +s3)) = h
  join(o, n, vs, bs, xs, c, g, a, ws, u, ps, start, size, lx, b1, b2, b3, r1, r2, r3, k, V.does(L.Op.code(), n, ws, u, b3, ps, u, start, size, {==}, s3, op))

def two(+o: Bh.Jump, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +xs: List<&2, U32>, +c: U32, +g: U32, +a: U32, +ws: List<&2, U32>, +u: Mm.Buffers, +ps: List<&2, U32>, +start: U32, +size: Nat, +lx: Pt.Long(xs), +b1: Mm.Buffers, +r1: {L.Does(L.Fetch.code(), n, Me.St{vs, bs}) == Some{Me.St{xs, b1}} : Maybe<&2, Me.St>},
  k: Codes.in(o, vs, xs, c, g, a, ws), +op: J.Runs(L.Op.code(), ws, u, ps, u), +bef: J.Runs(L.Before.code(), Pt.On(xs, g), v, ws, u), h: V.Ended(Bh.Op(o), n, xs, b1, Pt.On(xs, g), v, start, size)) -> Stepped(n, Me.St{vs, bs}, ps, u, start, size):
  (+b2, (+r2, +s2)) = h
  three(o, n, vs, bs, xs, c, g, a, ws, u, ps, start, size, lx, b1, b2, r1, r2, k, op, V.does(L.Before.code(), n, Pt.On(xs, g), v, b2, ws, u, start, size, {==}, s2, bef))

def one(+o: Bh.Jump, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +xs: List<&2, U32>, +c: U32, +g: U32, +a: U32, +ws: List<&2, U32>, +u: Mm.Buffers, +ps: List<&2, U32>, +start: U32, +size: Nat, +lx: Pt.Long(xs), k: Codes.in(o, vs, xs, c, g, a, ws), +op: J.Runs(L.Op.code(), ws, u, ps, u), +bef: J.Runs(L.Before.code(), Pt.On(xs, g), v, ws, u),
  +mk: J.Runs(Bh.Op(o), xs, v, Pt.On(xs, g), v), h: V.Ended(L.Fetch.code(), n, vs, bs, xs, v, start, size)) -> Stepped(n, Me.St{vs, bs}, ps, u, start, size):
  (+b1, (+r1, +s1)) = h
  two(o, n, vs, v, bs, xs, c, g, a, ws, u, ps, start, size, lx, b1, r1, k, op, bef, V.does(Bh.Op(o), n, xs, v, b1, Pt.On(xs, g), v, start, size, local(o), s1, mk))

# LEMMA. bs: the buffers of the lane n, v: what it sees of them
def steps(+o: Bh.Jump, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +xs: List<&2, U32>, +c: U32, +g: U32, +a: U32, +ws: List<&2, U32>, +u: Mm.Buffers, +ps: List<&2, U32>, +start: U32, +size: Nat, +lx: Pt.Long(xs), +s: V.Sees(vs, v, bs, start, size), h: Four(o, vs, v, xs, c, g, a, ws, u, ps)) -> Stepped(n, Me.St{vs, bs}, ps, u, start, size):
  match h:
    case Tuple{Tuple{+head, Tuple{+mk, Tuple{+bef, +op}}}, Tuple{Tuple{+st, Tuple{+hc, +co}}, Tuple{Tuple{+gn, Tuple{+hg, Tuple{+ha, +sp}}}, Tuple{+ht, Tuple{+hf, +hk}}}}}:
      one(o, n, vs, v, bs, xs, c, g, a, ws, u, ps, start, size, lx, ((st, (hc, co)), ((gn, (hg, ha)), (ht, hf))), op.run(o, ws, u, ps, c, ht, hf, hk, co, op), before.run(Pt.On(xs, g), v, ws, u, sp, bef), mk, V.does(L.Fetch.code(), n, vs, v, bs, xs, v, start, size, {==}, s, head))
