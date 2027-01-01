# The plain turn at a mark
# ========================
#
# The turn of the first module (Ma.Turn) goes over an instruction with a mark as over any other one. LEMMA plain: where a lane makes a turn with the mark (N.Bulk), and no scan is open, this plain turn runs too: both begin with the same head, and the
# instruction only goes on. So a way with such a step says of the first lane that its turn means something.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/group_quits.bend as Gq
import ../../Machine/proofs/asks_turn.bend as At
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/lane_same.bend as La
import ../../Link/proofs/cells.bend as Ce
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_track.bend as Tr
import ./lanes_over_run.bend as Ov

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# A code that reads and sets only the variables of the machine
# ------------------------------------------------------------

def Reads(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      True{}
    case Sh.Exp.var{i}:
      Gt.Has(Gt.First(), i, 0)
    case Sh.Exp.at{_, i}:
      Reads(i)
    case Sh.Exp.op{_, x, y}:
      Reads(x) && Reads(y)
    case Sh.Exp.pick{c, x, y}:
      Reads(c) && (Reads(x) && Reads(y))
    case _:
      False{}

def Easy(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{w, e, d}:
      Reads(e) && (Gt.Has(Gt.First(), w, 0) && Easy(d))
    case Sh.Code.if{t, a, b, d}:
      Reads(t) && (Easy(a) && (Easy(b) && Easy(d)))
    case _:
      False{}

def has(+vs: Vs(), +i: U32, +full: Gt.Full(vs), +h: Yes(Gt.Has(Gt.First(), i, 0))) -> Yes(Gt.Has(Gt.Shape(vs), i, 0)):
  %Equal.sym(Vs(), Gt.Shape(vs), Gt.First(), full) : Yes(Gt.Has(_, i, 0))
  h

def var.of(+vs: Vs(), +more: Vs(), +i: U32, p: Sigma<&2, &2, U32, x => {Me.At(U32, vs, i, 0) == Some{x} : Mu()}>) -> {Me.At(U32, List.append(&2, U32, vs, more), i, 0) == Me.At(U32, vs, i, 0) : Mu()}:
  match p:
    case Tuple{+x, +e}:
      Equal.trans(Mu(), Me.At(U32, List.append(&2, U32, vs, more), i, 0), Some{x}, Me.At(U32, vs, i, 0), Gt.at.app(vs, more, i, 0, x, e), Equal.sym(Mu(), Me.At(U32, vs, i, 0), Some{x}, e))

def exp(e: Sh.Exp, +vs: Vs(), +more: Vs(), +v: Mm.Buffers, +full: Gt.Full(vs), +ok: Yes(Reads(e))) -> {Me.Exp.eval(e, 0, List.append(&2, U32, vs, more), v) == Me.Exp.eval(e, 0, vs, v) : Mu()}:
  match e:
    case Sh.Exp.k{+x}:
      {==}
    case Sh.Exp.var{+i}:
      var.of(vs, more, i, Ts.some(vs, i, 0, has(vs, i, full, ok)))
    case Sh.Exp.at{+b, +i}:
      Equal.cong(Mu(), Mu(), z => Maybe.bind(&2, U32, U32, z, j => Me.Read(v, b, j)), Me.Exp.eval(i, 0, List.append(&2, U32, vs, more), v), Me.Exp.eval(i, 0, vs, v), exp(i, vs, more, v, full, ok))
    case Sh.Exp.op{+o, +x, +y}:
      %exp(x, vs, more, v, full, K.and.l(Reads(x), Reads(y), ok)) : {Me.Exp.eval(Sh.Exp.op{o, x, y}, 0, List.append(&2, U32, vs, more), v) == Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, 0, vs, v), b => Me.Bin.eval(o, a, b))) : Mu()}
      %exp(y, vs, more, v, full, K.and.r(Reads(x), Reads(y), ok)) : {Me.Exp.eval(Sh.Exp.op{o, x, y}, 0, List.append(&2, U32, vs, more), v) == Maybe.bind(&2, U32, U32, Me.Exp.eval(x, 0, List.append(&2, U32, vs, more), v), +a => Maybe.bind(&2, U32, U32, _, b => Me.Bin.eval(o, a, b))) : Mu()}
      {==}
    case Sh.Exp.pick{+c, +x, +y}:
      +ok2 = K.and.r(Reads(c), Reads(x) && Reads(y), ok)
      %exp(c, vs, more, v, full, K.and.l(Reads(c), Reads(x) && Reads(y), ok)) : {Me.Exp.eval(Sh.Exp.pick{c, x, y}, 0, List.append(&2, U32, vs, more), v) == Maybe.bind(&2, U32, U32, _, +t => Maybe.bind(&2, U32, U32, Me.Exp.eval(x, 0, vs, v), +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, 0, vs, v), b => Some{Me.Pick(t, a, b)}))) : Mu()}
      %exp(x, vs, more, v, full, K.and.l(Reads(x), Reads(y), ok2)) : {Me.Exp.eval(Sh.Exp.pick{c, x, y}, 0, List.append(&2, U32, vs, more), v) == Maybe.bind(&2, U32, U32, Me.Exp.eval(c, 0, List.append(&2, U32, vs, more), v), +t => Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, 0, vs, v), b => Some{Me.Pick(t, a, b)}))) : Mu()}
      %exp(y, vs, more, v, full, K.and.r(Reads(x), Reads(y), ok2)) : {Me.Exp.eval(Sh.Exp.pick{c, x, y}, 0, List.append(&2, U32, vs, more), v) == Maybe.bind(&2, U32, U32, Me.Exp.eval(c, 0, List.append(&2, U32, vs, more), v), +t => Maybe.bind(&2, U32, U32, Me.Exp.eval(x, 0, List.append(&2, U32, vs, more), v), +a => Maybe.bind(&2, U32, U32, _, b => Some{Me.Pick(t, a, b)}))) : Mu()}
      {==}
    case Sh.Exp.ones{_}:
      K.ff({Me.Exp.eval(e, 0, List.append(&2, U32, vs, more), v) == Me.Exp.eval(e, 0, vs, v) : Mu()}, ok)
    case Sh.Exp.lane{}:
      {==}

# the run e on the variables of the machine alone ends as s, which has the own variables of the lane besides
def Less(+more: Vs(), +v: Mm.Buffers, +s: Me.St, +e: R.End()) -> Data:
  Hp.Ex(Vs(), ws => Gc.And({e == Some{Me.St{ws, v}} : R.End()}, Gc.And({Me.St{List.append(&2, U32, ws, more), v} == s : Me.St}, Gt.Full(ws))))

def less.pick(b: Bool, -A: R.End(), -B: R.End(), +C: R.End(), +D: R.End(), +more: Vs(), +v: Mm.Buffers, +s: Me.St, h: {Bool.pick(R.End(), b, A, B) == Some{s} : R.End()}, f: {A == Some{s} : R.End()} -> Less(more, v, s, C), g: {B == Some{s} : R.End()} -> Less(more, v, s, D)) -> Less(more, v, s, Bool.pick(R.End(), b, C, D)):
  match b:
    case True{}:
      f(h)
    case False{}:
      g(h)

def less.then(+r: R.End(), +d: Sh.Code, +k: U32, +i: U32, +more: Vs(), +v: Mm.Buffers, +us: Vs(), +y: Mm.Buffers, +s: Me.St, h: Less(more, v, Me.St{us, y}, r), +q: {R.Run(d, k, i, us, y) == Some{s} : R.End()},
  next: @+ws: Vs() -> @+fw: Gt.Full(ws) -> @+p: {R.Run(d, k, i, List.append(&2, U32, ws, more), v) == Some{s} : R.End()} -> Less(more, v, s, R.Run(d, k, i, ws, v))) -> Less(more, v, s, R.Then(r, d, k, i)):
  match h:
    case Tuple{+ws, Tuple{+e, Tuple{+j, +fw}}}:
      +e1 = {Equal.cong(Me.St, Vs(), z => C.St.vs(z), Me.St{List.append(&2, U32, ws, more), v}, Me.St{us, y}, j) : {List.append(&2, U32, ws, more) == us : Vs()}}
      +e2 = {Equal.cong(Me.St, Mm.Buffers, z => C.St.bs(z), Me.St{List.append(&2, U32, ws, more), v}, Me.St{us, y}, j) : {v == y : Mm.Buffers}}
      R.then(z => Less(more, v, s, z), r, d, k, i, ws, v, e, next(ws)(fw)((%Equal.sym(Vs(), List.append(&2, U32, ws, more), us, e1) : {R.Run(d, k, i, _, v) == Some{s} : R.End()}; (%Equal.sym(Mm.Buffers, v, y, e2) : {R.Run(d, k, i, us, _) == Some{s} : R.End()}; q))))

def less.if(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, +x: U32, +more: Vs(), +s: Me.St, h: R.Is(t, vs, v, x),
  r: Less(more, v, s, R.Then(Bool.pick(R.End(), U32.is_ne(x, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), d, k, i))) -> Less(more, v, s, R.Run(Sh.Code.if{t, a, b, d}, k, i, vs, v)):
  %Equal.sym(Mu(), Me.Exp.eval(t, 0, vs, v), Some{x}, h) : Less(more, v, s, Maybe.bind(&2, U32, Me.St, _, x => R.Then(Bool.pick(R.End(), U32.is_ne(x, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), d, k, i)))
  r

# LEMMA: such a code does the same without the own variables of the lane
def less(c: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +more: Vs(), +v: Mm.Buffers, +s: Me.St, +ok: Yes(Easy(c)), +full: Gt.Full(vs), run: {R.Run(c, k, i, List.append(&2, U32, vs, more), v) == Some{s} : R.End()}) -> Less(more, v, s, R.Run(c, k, i, vs, v)):
  match c:
    case Sh.Code.end{}:
      (vs, ({==}, (K.some.inj(Me.St, Me.St{List.append(&2, U32, vs, more), v}, s, run), full)))
    case Sh.Code.set{+w, +e, +d}:
      +o1 = {K.and.l(Reads(e), Gt.Has(Gt.First(), w, 0) && Easy(d), ok) : Yes(Reads(e))}
      +o2 = {K.and.r(Reads(e), Gt.Has(Gt.First(), w, 0) && Easy(d), ok) : Yes(Gt.Has(Gt.First(), w, 0) && Easy(d))}
      +o3 = {K.and.l(Gt.Has(Gt.First(), w, 0), Easy(d), o2) : Yes(Gt.Has(Gt.First(), w, 0))}
      X.given(U32, Me.St, Less(more, v, s, R.Run(Sh.Code.set{w, e, d}, k, i, vs, v)), Me.Exp.eval(e, 0, List.append(&2, U32, vs, more), v), x => R.Run(d, k, i, Me.With(U32, List.append(&2, U32, vs, more), w, 0, x), v), s, run, +x => +p => r =>
        R.set(z => Less(more, v, s, z), w, e, d, k, i, vs, v, x, Equal.trans(Mu(), Me.Exp.eval(e, 0, vs, v), Me.Exp.eval(e, 0, List.append(&2, U32, vs, more), v), Some{x}, Equal.sym(Mu(), Me.Exp.eval(e, 0, List.append(&2, U32, vs, more), v), Me.Exp.eval(e, 0, vs, v), exp(e, vs, more, v, full, o1)), p),
          less(d, k, i, Me.With(U32, vs, w, 0, x), more, v, s, K.and.r(Gt.Has(Gt.First(), w, 0), Easy(d), o2), Equal.trans(Vs(), Gt.Shape(Me.With(U32, vs, w, 0, x)), Gt.Shape(vs), Gt.First(), Gt.shape.with(vs, w, 0, x), full),
            (%Gt.with.app(vs, more, w, 0, x, has(vs, w, full, o3)) : {R.Run(d, k, i, _, v) == Some{s} : R.End()}; r))))
    case Sh.Code.put{+b, +at, +e, +d}:
      K.ff(Less(more, v, s, R.Run(Sh.Code.put{b, at, e, d}, k, i, vs, v)), ok)
    case Sh.Code.if{+t, +a, +b, +d}:
      +o1 = {K.and.l(Reads(t), Easy(a) && (Easy(b) && Easy(d)), ok) : Yes(Reads(t))}
      +o2 = {K.and.r(Reads(t), Easy(a) && (Easy(b) && Easy(d)), ok) : Yes(Easy(a) && (Easy(b) && Easy(d)))}
      +o3 = {K.and.r(Easy(a), Easy(b) && Easy(d), o2) : Yes(Easy(b) && Easy(d))}
      +ws = List.append(&2, U32, vs, more)
      X.given(U32, Me.St, Less(more, v, s, R.Run(Sh.Code.if{t, a, b, d}, k, i, vs, v)), Me.Exp.eval(t, 0, ws, v), x => R.Then(Bool.pick(R.End(), U32.is_ne(x, 0), R.Run(a, k, i, ws, v), R.Run(b, k, i, ws, v)), d, k, i), s, run, +x => +p => r =>
        less.if(t, a, b, d, k, i, vs, v, x, more, s, Equal.trans(Mu(), Me.Exp.eval(t, 0, vs, v), Me.Exp.eval(t, 0, ws, v), Some{x}, Equal.sym(Mu(), Me.Exp.eval(t, 0, ws, v), Me.Exp.eval(t, 0, vs, v), exp(t, vs, more, v, full, o1)), p),
          C.ran(Less(more, v, s, R.Then(Bool.pick(R.End(), U32.is_ne(x, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), d, k, i)), Bool.pick(R.End(), U32.is_ne(x, 0), R.Run(a, k, i, ws, v), R.Run(b, k, i, ws, v)), us => cs => R.Run(d, k, i, us, cs), s, r, +us => +y => +p2 => +r2 =>
            less.then(Bool.pick(R.End(), U32.is_ne(x, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), d, k, i, more, v, us, y, s,
              less.pick(U32.is_ne(x, 0), R.Run(a, k, i, ws, v), R.Run(b, k, i, ws, v), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v), more, v, Me.St{us, y}, p2,
                g => less(a, k, i, vs, more, v, Me.St{us, y}, K.and.l(Easy(a), Easy(b) && Easy(d), o2), full, g), g => less(b, k, i, vs, more, v, Me.St{us, y}, K.and.l(Easy(b), Easy(d), o3), full, g)), r2,
              +zs => +fz => +q => less(d, k, i, zs, more, v, s, K.and.r(Easy(b), Easy(d), o3), fz, q)))))
    case Sh.Code.switch{+e, +cs, +d}:
      K.ff(Less(more, v, s, R.Run(Sh.Code.switch{e, cs, d}, k, i, vs, v)), ok)
    case Sh.Code.case{+a, +d}:
      K.ff(Less(more, v, s, R.Run(Sh.Code.case{a, d}, k, i, vs, v)), ok)

# After the head
# --------------

def Num(+xs: Vs(), +v: Mm.Buffers) -> Data:
  R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), xs, v, 61)

# the end of the turn, when there is nothing to put in a frame
def tested(+us: Vs(), +v: Mm.Buffers, +nx: U32, +l: U32, +a: Num(us, v), +hn: R.Is(Ma.V(Ma.Next()), us, v, nx), +hl: R.Is(Ma.V(Ma.Left()), us, v, l), hm: R.Is(Ma.V(Ma.Many.var()), us, v, 0)) ->
  Gt.Runs(Ma.Tested(Ks.Turn.tail()), 0, 0, us, v, Gq.Tail.vars(us, nx, l), v):
  +ws = Gq.Tail.vars(us, nx, l)
  +more = {Sh.Code.if{Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Ma.Floats(), Ma.Given()} : Sh.Code}
  Equal.trans(R.End(), R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, us, v), R.Run(Ts.No(), 0, 0, us, v), Some{Me.St{ws, v}}, Ts.tested.no(us, v, 61, a, {==}),
    R.if.no(q => {q == Some{Me.St{ws, v}} : R.End()}, Ma.K(0), Ma.End(), more, Ks.Turn.tail(), 0, 0, us, v, 0, {==}, {==},
      R.if.yes(q => {R.Then(q, Ks.Turn.tail(), 0, 0) == Some{Me.St{ws, v}} : R.End()}, Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Ma.Floats(), Ma.Given(), 0, 0, us, v, 1,
        R.bin(Sh.Bin.lt{}, Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71), us, v, 61, 71, 1, a, {==}, {==}), {==},
          R.then(q => {R.Then(q, Ks.Turn.tail(), 0, 0) == Some{Me.St{ws, v}} : R.End()}, Some{Me.St{us, v}}, Ma.Given(), 0, 0, us, v, {==},
            R.then(q => {q == Some{Me.St{ws, v}} : R.End()}, R.Run(Ma.Given(), 0, 0, us, v), Ks.Turn.tail(), 0, 0, us, v, Gq.given.none(us, v, hm), Gq.tail(us, v, nx, l, hn, hl))))))

def Ends(+v: Mm.Buffers, +e: R.End()) -> Data:
  Hp.Ex(Vs(), ws => {e == Some{Me.St{ws, v}} : R.End()})

def go.is(+xs: Vs(), +v: Mm.Buffers) -> {R.Run(Ma.Ops.cases(Ma.Ops.all()), 61, 0, xs, v) == R.Run(Ma.Op.code(Ma.Op.go{}), 61, 61, xs, v) : R.End()}:
  {==}

def sw.at(+xs: Vs(), +v: Mm.Buffers, +a: Num(xs, v), +m: R.Is(Ma.V(Ma.Many.var()), xs, v, 0), +full: Gt.Full(xs), nx: Sigma<&2, &2, U32, x => R.Is(Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PD())), xs, v, x)>, l: Sigma<&2, &2, U32, x => R.Is(Ma.V(Ma.Left()), xs, v, x)>) -> Ends(v, R.Run(Ks.Turn.sw(), 0, 0, xs, v)):
  match nx l:
    case Tuple{+n, +hn} Tuple{+l, +hl}:
      +zs = Me.With(U32, xs, Ma.Next(), 0, n)
      +a1 = {Equal.trans(Mu(), Me.Exp.eval(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), 0, zs, v), Me.Exp.eval(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), 0, xs, v), Some{61},
        Equal.cong(Mu(), Mu(), z => Maybe.bind(&2, U32, U32, z, x => Some{U32.and(x, 127)}), Me.At(U32, zs, Ma.Code(), 0), Me.At(U32, xs, Ma.Code(), 0), Le.with.other(xs, Ma.Next(), Ma.Code(), 0, n, {==})), a) : Num(zs, v)}
      (Gq.Tail.vars(zs, n, l), R.switch(q => {q == Some{Me.St{Gq.Tail.vars(zs, n, l), v}} : R.End()}, Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.Ops.cases(Ma.Ops.all()), Ma.Tested(Ks.Turn.tail()), 0, 0, xs, v, 61, a,
        R.then(q => {q == Some{Me.St{Gq.Tail.vars(zs, n, l), v}} : R.End()}, R.Run(Ma.Ops.cases(Ma.Ops.all()), 61, 0, xs, v), Ma.Tested(Ks.Turn.tail()), 0, 0, zs, v,
          Equal.trans(R.End(), R.Run(Ma.Ops.cases(Ma.Ops.all()), 61, 0, xs, v), R.Run(Ma.Op.code(Ma.Op.go{}), 61, 61, xs, v), Some{Me.St{zs, v}}, go.is(xs, v),
            R.set(q => {q == Some{Me.St{zs, v}} : R.End()}, Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PD())), Ma.End(), 61, 61, xs, v, n, hn, {==})),
          tested(zs, v, n, l, a1, Le.with.same(xs, Ma.Next(), 0, n, At.there(xs, Ma.Next(), full, {==})), Equal.trans(Mu(), Me.At(U32, zs, Ma.Left(), 0), Me.At(U32, xs, Ma.Left(), 0), Some{l}, Le.with.other(xs, Ma.Next(), Ma.Left(), 0, n, {==}), hl),
            Equal.trans(Mu(), Me.At(U32, zs, Ma.Many.var(), 0), Me.At(U32, xs, Ma.Many.var(), 0), Some{0}, Le.with.other(xs, Ma.Next(), Ma.Many.var(), 0, n, {==}), m)))))

def sw(+xs: Vs(), +v: Mm.Buffers, +a: Num(xs, v), +m: R.Is(Ma.V(Ma.Many.var()), xs, v, 0), +full: Gt.Full(xs)) -> Ends(v, R.Run(Ks.Turn.sw(), 0, 0, xs, v)):
  sw.at(xs, v, a, m, full, Ts.total(Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PD())), xs, v, {==}, full), Ts.total(Ma.V(Ma.Left()), xs, v, {==}, full))

# The turn
# --------

def turn.with(+vs: Vs(), +v: Mm.Buffers, +more: Vs(), +s: Me.St, +pc: U32, +k: U32, +fv: Gt.Full(vs), +hp: S.Vars.has(vs, Ma.Pc(), pc), +r: {Me.Read(v, 3, pc) == Some{k} : Mu()}, +e: {U32.and(k, 127) == 61 : U32}, h: Less(more, v, s, R.Run(Ks.Turn.head(), 0, 0, vs, v))) -> Ends(v, R.Run(Ma.Turn(), 0, 0, vs, v)):
  match h:
    case Tuple{+xs, Tuple{+run, Tuple{_, +fx}}}:
      %Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, vs, v), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Ks.Turn.sw(), 0, 0), Ts.turn.split(vs, v)) : Ends(v, _)
      R.then(q => Ends(v, q), R.Run(Ks.Turn.head(), 0, 0, vs, v), Ks.Turn.sw(), 0, 0, xs, v, run, sw(xs, v,
        (%Equal.trans(U32, U32.and(U32.and(k, 255), 127), U32.and(k, 127), 61, Ce.u32.and.assoc(k, 255, 127), e) : R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), xs, v, _); Ov.code.is(xs, v, U32.and(k, 255), Ov.head.code(vs, v, pc, k, xs, v, Ov.fits.full(vs, fv), hp, r, run))),
        At.many(vs, v, xs, fv, run), fx))

def turn(+vs: Vs(), +v: Mm.Buffers, +more: Vs(), +s: Me.St, +pc: U32, +k: U32, +fv: Gt.Full(vs), +hp: S.Vars.has(vs, Ma.Pc(), pc), +r: {Me.Read(v, 3, pc) == Some{k} : Mu()}, +e: {U32.and(k, 127) == 61 : U32}, +run: {R.Run(G.Group.turn(), 0, 0, List.append(&2, U32, vs, more), v) == Some{s} : R.End()}) -> Ends(v, R.Run(Ma.Turn(), 0, 0, vs, v)):
  +ws = List.append(&2, U32, vs, more)
  C.ran(Ends(v, R.Run(Ma.Turn(), 0, 0, vs, v)), R.Run(Ks.Turn.head(), 0, 0, ws, v), us => ds => R.Run(Gt.Group.sw(), 0, 0, us, ds), s,
    Equal.trans(R.End(), R.Then(R.Run(Ks.Turn.head(), 0, 0, ws, v), Gt.Group.sw(), 0, 0), R.Run(G.Group.turn(), 0, 0, ws, v), Some{s}, Equal.sym(R.End(), R.Run(G.Group.turn(), 0, 0, ws, v), R.Then(R.Run(Ks.Turn.head(), 0, 0, ws, v), Gt.Group.sw(), 0, 0), La.turn.is(ws, v)), run),
    +xs => +y => +p => +q => turn.with(vs, v, more, Me.St{xs, y}, pc, k, fv, hp, r, e, less(Ks.Turn.head(), 0, 0, vs, more, v, Me.St{xs, y}, {==}, fv, p)))

# a step of a turn with no mark from d and v, to somewhere
def Goes(+two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(S.Cpu, y => Hp.Ex(Mm.Buffers, w => Hp.Ex(N.Halfs(), gs => Tr.Step(Tr.Act.turn{}, two, d, v, y, w, gs))))

def step.of(+two: Nat, +d: S.Cpu, +v: Mm.Buffers, +vs: Vs(), +ws: Vs(), +f: Tr.From(two, vs, d), +t: N.Turned(two, vs, v, ws, v), h: Hp.Ex(S.Cpu, y => S.Vars.cpu(ws, y))) -> Goes(two, d, v):
  match h:
    case Tuple{+y, +c}:
      (y, (v, (N.Turn.half(ws, v), (vs, (ws, (f, (t, (c, {==}))))))))

def turned.of(+two: Nat, +d: S.Cpu, +v: Mm.Buffers, +vs: Vs(), +f: Tr.From(two, vs, d), +st: S.Control.is(v, 0, 0), +sc: N.Scan.none(v, two), h: Ends(v, R.Run(Ma.Turn(), 0, 0, vs, v))) -> Goes(two, d, v):
  match h:
    case Tuple{+ws, +run}:
      step.of(two, d, v, vs, ws, f, ((st, Inr{sc}), run), Tr.cpu.there(ws, v, Gt.turn.full(vs, v, ws, v, K.p2.fst(Gt.Full(vs), Gc.And(S.Vars.cpu(vs, d), S.Vars.has(vs, Ma.Two(), Gr.U(two))), f), run)))

# LEMMA
def plain(+two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d3: S.Cpu, +w: Mm.Buffers, +sc: N.Scan.none(v, two), h: Tr.Step(Tr.Act.bulk{d3, w}, two, d, v, d2, u, gs)) -> Goes(two, d, v):
  match h:
    case Tuple{_, Tuple{+vs, Tuple{+ws, Tuple{+f, Tuple{Tuple{+xs, Tuple{+ys, Tuple{Tuple{+st, Tuple{+pc, Tuple{+k, Tuple{+hp, Tuple{+r, Tuple{+m, _}}}}}}, Tuple{_, Tuple{_, +run}}}}}, _}}}}}:
      turned.of(two, d, v, vs, f, st, sc, turn(vs, v, xs, Me.St{List.append(&2, U32, ws, ys), u}, pc, k, K.p2.fst(Gt.Full(vs), Gc.And(S.Vars.cpu(vs, d), S.Vars.has(vs, Ma.Two(), Gr.U(two))), f), hp, r, m, run))
