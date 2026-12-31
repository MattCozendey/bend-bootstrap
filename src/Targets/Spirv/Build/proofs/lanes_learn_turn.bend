# The whole turn in which the first lane begins to look which forks are there
# ===========================================================================
#
# G.Group.turn of ../../Machine/group.bend, when the late value is 2: the three operations that may have to do with forks say then in Goes that Jumps comes, whatever the frame is. LEMMA turn: the head, the mark, and
# lanes_learn_begins.bend. The jump is one of the three, with a frame, and not the first jump of a collection or the end of the turn.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/ks.bend as Ks
import ../../../shared/word.bend as Wt
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/group_turn.bend as Gt
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_joins.bend as Jo
import ./lanes_turn_marked.bend as Tm
import ./lanes_learn_begins.bend as Lb

def Vals() -> Data:
  List<&2, U32>

# A question that reads no buffer has an answer
# ---------------------------------------------

def Total(o: Sh.Bin) -> Bool:
  match o:
    case Sh.Bin.and{}:
      True{}
    case Sh.Bin.or{}:
      True{}
    case Sh.Bin.eq{}:
      True{}
    case Sh.Bin.ne{}:
      True{}
    case Sh.Bin.lt{}:
      True{}
    case _:
      False{}

def Pure(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      True{}
    case Sh.Exp.var{+i}:
      Le.Ok(i) || U32.is_eq(i, G.Vars())
    case Sh.Exp.op{o, x, y}:
      Total(o) && (Pure(x) && Pure(y))
    case _:
      False{}

def total(o: Sh.Bin, +a: U32, +b: U32, h: {Total(o) == True{} : Bool}) -> Hp.Ex(U32, z => {Me.Bin.eval(o, a, b) == Some{z} : Maybe<&2, U32>}):
  match o:
    case Sh.Bin.and{}:
      (U32.and(a, b), {==})
    case Sh.Bin.or{}:
      (U32.or(a, b), {==})
    case Sh.Bin.eq{}:
      (Me.Bit(U32.is_eq(a, b)), {==})
    case Sh.Bin.ne{}:
      (Me.Bit(U32.is_ne(a, b)), {==})
    case Sh.Bin.lt{}:
      (Me.Bit(U32.is_lt(a, b)), {==})
    case Sh.Bin.add{}:
      K.ff(Hp.Ex(U32, z => {Me.Bin.eval(Sh.Bin.add{}, a, b) == Some{z} : Maybe<&2, U32>}), h)
    case Sh.Bin.sub{}:
      K.ff(Hp.Ex(U32, z => {Me.Bin.eval(Sh.Bin.sub{}, a, b) == Some{z} : Maybe<&2, U32>}), h)
    case Sh.Bin.mul{}:
      K.ff(Hp.Ex(U32, z => {Me.Bin.eval(Sh.Bin.mul{}, a, b) == Some{z} : Maybe<&2, U32>}), h)
    case Sh.Bin.div{}:
      K.ff(Hp.Ex(U32, z => {Me.Bin.eval(Sh.Bin.div{}, a, b) == Some{z} : Maybe<&2, U32>}), h)
    case Sh.Bin.mod{}:
      K.ff(Hp.Ex(U32, z => {Me.Bin.eval(Sh.Bin.mod{}, a, b) == Some{z} : Maybe<&2, U32>}), h)
    case Sh.Bin.xor{}:
      K.ff(Hp.Ex(U32, z => {Me.Bin.eval(Sh.Bin.xor{}, a, b) == Some{z} : Maybe<&2, U32>}), h)
    case Sh.Bin.shl{}:
      K.ff(Hp.Ex(U32, z => {Me.Bin.eval(Sh.Bin.shl{}, a, b) == Some{z} : Maybe<&2, U32>}), h)
    case Sh.Bin.shr{}:
      K.ff(Hp.Ex(U32, z => {Me.Bin.eval(Sh.Bin.shr{}, a, b) == Some{z} : Maybe<&2, U32>}), h)
    case Sh.Bin.ge{}:
      K.ff(Hp.Ex(U32, z => {Me.Bin.eval(Sh.Bin.ge{}, a, b) == Some{z} : Maybe<&2, U32>}), h)

def Value(+e: Sh.Exp, +vs: Vals(), +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, x => R.Is(e, vs, v, x))

def op.join(+o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +vs: Vals(), +v: Mm.Buffers, +p: U32, +q: U32, +hp: R.Is(x, vs, v, p), +hq: R.Is(y, vs, v, q), t: Hp.Ex(U32, z => {Me.Bin.eval(o, p, q) == Some{z} : Maybe<&2, U32>})) -> Value(Sh.Exp.op{o, x, y}, vs, v):
  (+z, +hz) = t
  (z, R.bin(o, x, y, vs, v, p, q, z, hp, hq, hz))

def op.value(+o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +vs: Vals(), +v: Mm.Buffers, +h: {Total(o) == True{} : Bool}, a: Value(x, vs, v), b: Value(y, vs, v)) -> Value(Sh.Exp.op{o, x, y}, vs, v):
  (+p, +hp) = a
  (+q, +hq) = b
  op.join(o, x, y, vs, v, p, q, hp, hq, total(o, p, q, h))

# the lane has a variable more than its own: how many lanes take part
def var.value(b: Bool, +i: U32, +vs: Vals(), +v: Mm.Buffers, +r: Le.Room(vs), +w: U32, +hw: S.Vars.has(vs, G.Vars(), w), e: {Le.Ok(i) == b : Bool}, h: {Bool.or(b, U32.is_eq(i, G.Vars())) == True{} : Bool}) -> Value(G.V(i), vs, v):
  match b:
    case True{}:
      (T.D(vs, i), T.held(vs, i, r, e))
    case False{}:
      %Equal.sym(U32, i, G.Vars(), Q.eq.of(i, G.Vars(), h)) : Value(G.V(_), vs, v)
      (w, hw)

def value(e: Sh.Exp, +vs: Vals(), +v: Mm.Buffers, +r: Le.Room(vs), +w: U32, +hw: S.Vars.has(vs, G.Vars(), w), +ok: {Pure(e) == True{} : Bool}) -> Value(e, vs, v):
  match e ok:
    case Sh.Exp.k{+x} _:
      (x, {==})
    case Sh.Exp.var{+i} +h:
      var.value(Le.Ok(i), i, vs, v, r, w, hw, {==}, h)
    case Sh.Exp.op{+o, +x, +y} +h:
      +h2 = K.and.r(Total(o), Pure(x) && Pure(y), h)
      op.value(o, x, y, vs, v, K.and.l(Total(o), Pure(x) && Pure(y), h), value(x, vs, v, r, w, hw, K.and.l(Pure(x), Pure(y), h2)), value(y, vs, v, r, w, hw, K.and.r(Pure(x), Pure(y), h2)))
    case Sh.Exp.at{+b, +i} h:
      K.ff(Value(Sh.Exp.at{b, i}, vs, v), h)
    case Sh.Exp.ones{+x} h:
      K.ff(Value(Sh.Exp.ones{x}, vs, v), h)
    case Sh.Exp.pick{+c, +x, +y} h:
      K.ff(Value(Sh.Exp.pick{c, x, y}, vs, v), h)
    case Sh.Exp.lane{} h:
      K.ff(Value(Sh.Exp.lane{}, vs, v), h)

# The mark
# --------

# the bit 1 is there
def Two(x: U32) -> Bool:
  match x:
    case U32{WCon{_, WCon{b, _}}}:
      b

def two.left(x: U32, y: U32, h: {Two(x) == True{} : Bool}) -> {Two(U32.or(x, y)) == True{} : Bool}:
  match x y h:
    case U32{WCon{_, WCon{+b, _}}} U32{WCon{_, WCon{+c, _}}} +e:
      %Equal.sym(Bool, b, True{}, e) : {Bool.or(_, c) == True{} : Bool}
      {==}

def or.true(b: Bool) -> {Bool.or(b, True{}) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def two.right(x: U32, y: U32, h: {Two(y) == True{} : Bool}) -> {Two(U32.or(x, y)) == True{} : Bool}:
  match x y h:
    case U32{WCon{_, WCon{+b, _}}} U32{WCon{_, WCon{+c, _}}} +e:
      %Equal.sym(Bool, c, True{}, e) : {Bool.or(b, _) == True{} : Bool}
      or.true(b)

def two.if(b: Bool, +x: U32, +h: {Two(x) == True{} : Bool}, +e: {U32.is_eq(x, 0) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, (%Q.eq.of(x, 0, e) : {Two(_) == True{} : Bool}; h))
    case False{}:
      {==}

def two.not(+x: U32, +h: {Two(x) == True{} : Bool}) -> {U32.is_eq(x, 0) == False{} : Bool}:
  two.if(U32.is_eq(x, 0), x, h, {==})

def Mark(+also: Sh.Exp) -> Sh.Exp:
  Ma.Join(also, Ma.Join(G.V(G.Join()), Ma.Join(G.V(G.Late.var()), Ma.Join(G.Due(), G.Soon()))))

def Marks(+also: Sh.Exp, +vs: Vals(), +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, g => Gc.And(R.Is(Mark(also), vs, v, g), {U32.is_eq(g, 0) == False{} : Bool}))

def marks.of(+also: Sh.Exp, +vs: Vals(), +v: Mm.Buffers, +hq: S.Vars.has(vs, G.Late.var(), 2), a: Value(also, vs, v), j: Value(G.V(G.Join()), vs, v), d: Value(Ma.Join(G.Due(), G.Soon()), vs, v)) -> Marks(also, vs, v):
  (+x, +hx) = a
  (+y, +hy) = j
  (+z, +hz) = d
  +m = {U32.or(2, z) : U32}
  +n = {U32.or(y, m) : U32}
  +t = {two.right(x, n, two.right(y, m, two.left(2, z, {==}))) : {Two(U32.or(x, n)) == True{} : Bool}}
  (U32.or(x, n), (R.bin(Sh.Bin.or{}, also, Ma.Join(G.V(G.Join()), Ma.Join(G.V(G.Late.var()), Ma.Join(G.Due(), G.Soon()))), vs, v, x, n, U32.or(x, n), hx,
    R.bin(Sh.Bin.or{}, G.V(G.Join()), Ma.Join(G.V(G.Late.var()), Ma.Join(G.Due(), G.Soon())), vs, v, y, m, n, hy, R.bin(Sh.Bin.or{}, G.V(G.Late.var()), Ma.Join(G.Due(), G.Soon()), vs, v, 2, z, m, hq, hz, {==}), {==}), {==}), two.not(U32.or(x, n), t)))

def marks(+also: Sh.Exp, +vs: Vals(), +v: Mm.Buffers, +r: Le.Room(vs), +w: U32, +hw: S.Vars.has(vs, G.Vars(), w), +hq: S.Vars.has(vs, G.Late.var(), 2), +ok: {Pure(also) == True{} : Bool}) -> Marks(also, vs, v):
  marks.of(also, vs, v, hq, value(also, vs, v, r, w, hw, ok), value(G.V(G.Join()), vs, v, r, w, hw, {==}), value(Ma.Join(G.Due(), G.Soon()), vs, v, r, w, hw, {==}))

# The three operations
# --------------------

type Way is Data:
  Way.one{}
  Way.two{}
  Way.goto{}

def Op(w: Way) -> Ma.Op:
  match w:
    case Way.one{}:
      Ma.Op.jump_one{}
    case Way.two{}:
      Ma.Op.jump_two{}
    case Way.goto{}:
      Ma.Op.goto_one{}

def Num(+w: Way) -> U32:
  Ma.Op.number(Op(w))

def Marked(+w: Way, +xs: Vals(), +y: Mm.Buffers) -> Data:
  Hp.Ex(U32, g => Gc.And(Gt.Runs(G.Group.cases(Ma.Ops.all()), Num(w), 0, xs, y, Me.With(U32, xs, G.Goes(), 0, g), y), {U32.is_eq(g, 0) == False{} : Bool}))

def marked.of(+l: Sh.Exp, +h: U32, +also: Sh.Exp, +o: Ma.Op, +k: U32, +xs: Vals(), +y: Mm.Buffers, +f: U32, +t: Le.There(xs, G.Goes()), hf: @+g: U32 -> R.Is(G.IsFrame(G.V(h)), Me.With(U32, xs, G.Goes(), 0, g), y, f), m: Marks(also, xs, y)) -> Hp.Ex(U32, g => Gc.And(Gt.Runs(G.Marked(o, l, G.V(h), also), k, k, xs, y, Me.With(U32, xs, G.Goes(), 0, g), y), {U32.is_eq(g, 0) == False{} : Bool})):
  (+g, (+hg, +nz)) = m
  (g, (Tm.marked(o, l, G.V(h), also, k, k, xs, y, g, f, t, hg, hf(g), nz), nz))

# the high half of the frame is in the variable i
def frame.of(+i: U32, +vs: Vals(), +v: Mm.Buffers, +h: U32, +hh: S.Vars.has(vs, i, h)) -> R.Is(G.IsFrame(G.V(i)), vs, v, Me.Bit(J.Jump.is_frame(h))):
  R.bin(Sh.Bin.eq{}, Ma.Shr(G.V(i), 7), G.K(Wt.Kind.frame()), vs, v, U32.shrn(h, 7n), Wt.Kind.frame(), Me.Bit(J.Jump.is_frame(h)), R.bin(Sh.Bin.shr{}, G.V(i), G.K(7), vs, v, h, 7, U32.shrn(h, 7n), hh, {==}, T.shr7(h)), {==}, {==})

def goes(+xs: Vals(), +g: U32) -> J.Sets(xs, Me.With(U32, xs, G.Goes(), 0, g), [G.Goes()]):
  ([Le.Known{G.Goes(), g}], ({==}, ({==}, {==})))

def Goto.also() -> Sh.Exp:
  Ma.Join(Ma.Eq(Ma.XH(), G.K(1920)), Ma.Join(Ma.Eq(Ma.Y(), G.V(G.Watch())), Ma.Eq(Ma.Y(), G.K(G.Bottom.bytes()))))

def marked.at(w: Way, +xs: Vals(), +y: Mm.Buffers, +r: Le.Room(xs), +n: U32, +hn: S.Vars.has(xs, G.Vars(), n), +hq: S.Vars.has(xs, G.Late.var(), 2), +hx: S.Vars.has(xs, Ma.XHi(), T.D(xs, Ma.XHi())), +hy: S.Vars.has(xs, Ma.YHi(), T.D(xs, Ma.YHi())), +t: Le.There(xs, G.Goes())) -> Marked(w, xs, y):
  match w:
    case Way.one{}:
      marked.of(Ma.X(), Ma.XHi(), G.K(0), Ma.Op.jump_one{}, Ma.Op.number(Ma.Op.jump_one{}), xs, y, Me.Bit(J.Jump.is_frame(T.D(xs, Ma.XHi()))), t, +g => frame.of(Ma.XHi(), Me.With(U32, xs, G.Goes(), 0, g), y, T.D(xs, Ma.XHi()), T.sets.stay(xs, Me.With(U32, xs, G.Goes(), 0, g), [G.Goes()], Ma.XHi(), T.D(xs, Ma.XHi()), r, {==}, goes(xs, g), hx)), marks(G.K(0), xs, y, r, n, hn, hq, {==}))
    case Way.two{}:
      marked.of(Ma.Y(), Ma.YHi(), G.K(0), Ma.Op.jump_two{}, Ma.Op.number(Ma.Op.jump_two{}), xs, y, Me.Bit(J.Jump.is_frame(T.D(xs, Ma.YHi()))), t, +g => frame.of(Ma.YHi(), Me.With(U32, xs, G.Goes(), 0, g), y, T.D(xs, Ma.YHi()), T.sets.stay(xs, Me.With(U32, xs, G.Goes(), 0, g), [G.Goes()], Ma.YHi(), T.D(xs, Ma.YHi()), r, {==}, goes(xs, g), hy)), marks(G.K(0), xs, y, r, n, hn, hq, {==}))
    case Way.goto{}:
      marked.of(Ma.Y(), Ma.YHi(), Goto.also(), Ma.Op.goto_one{}, Ma.Op.number(Ma.Op.goto_one{}), xs, y, Me.Bit(J.Jump.is_frame(T.D(xs, Ma.YHi()))), t, +g => frame.of(Ma.YHi(), Me.With(U32, xs, G.Goes(), 0, g), y, T.D(xs, Ma.YHi()), T.sets.stay(xs, Me.With(U32, xs, G.Goes(), 0, g), [G.Goes()], Ma.YHi(), T.D(xs, Ma.YHi()), r, {==}, goes(xs, g), hy)), marks(Goto.also(), xs, y, r, n, hn, hq, {==}))

def marked(+w: Way, +xs: Vals(), +y: Mm.Buffers, +r: Le.Room(xs), +n: U32, +hn: S.Vars.has(xs, G.Vars(), n), +hq: S.Vars.has(xs, G.Late.var(), 2)) -> Marked(w, xs, y):
  +hx = {T.held(xs, Ma.XHi(), r, {==}) : S.Vars.has(xs, Ma.XHi(), T.D(xs, Ma.XHi()))}
  +hy = {T.held(xs, Ma.YHi(), r, {==}) : S.Vars.has(xs, Ma.YHi(), T.D(xs, Ma.YHi()))}
  +t = {Le.there(xs, G.Goes(), r, {==}) : Le.There(xs, G.Goes())}
  marked.at(w, xs, y, r, n, hn, hq, hx, hy, t)

# LEMMA
# -----

# the variables behind the head of the turn: as Lb.Jumping, before the mark
def Fetched(+xs: Vals(), +c: U32, +w: Way, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +k: U32, +p: U32) -> Data:
  K.P2(K.P2(K.P2(S.Vars.has(xs, Ma.Code(), c), {U32.and(c, 127) == Num(w) : U32}), K.P2(S.Vars.has(xs, Ma.XL(), xl), K.P2(S.Vars.has(xs, Ma.XHi(), xh), K.P2(S.Vars.has(xs, Ma.YL(), yl), S.Vars.has(xs, Ma.YHi(), yh))))),
    K.P2(K.P2(S.Vars.has(xs, Ma.PD(), d), K.P2(S.Vars.has(xs, G.Late.var(), 2), K.P2(S.Vars.has(xs, Ma.Left(), k), S.Vars.has(xs, Ma.Pc(), p)))), K.P2(S.Vars.has(xs, G.Again(), 0), K.P2(S.Vars.has(xs, Ma.Sp(), 1), S.Vars.has(xs, G.Fail(), 0)))))

# the turn ends at the start of the walk. xs: behind the head
def Turned(+vs: Vals(), +v: Mm.Buffers, +xs: Vals(), +y: Mm.Buffers, +l: U32, +h: U32, +p: U32, +k: U32) -> Data:
  Hp.Ex(Vals(), zs => Gc.And(J.Runs(G.Group.turn(), vs, v, zs, y), Gc.And(J.Sets(xs, zs, List.append(&2, U32, [G.Goes()], Lb.Begun.vars())), Lb.Walks(zs, l, h, p, U32.sub(k, 1)))))

def six(w: Way) -> K.P2({U32.is_lt(Num(w), 6) == False{} : Bool}, {U32.is_lt(Num(w), 71) == True{} : Bool}):
  match w:
    case Way.one{}:
      ({==}, {==})
    case Way.two{}:
      ({==}, {==})
    case Way.goto{}:
      ({==}, {==})

def turned.of(+w: Way, +vs: Vals(), +v: Mm.Buffers, +xs: Vals(), +y: Mm.Buffers, +g: U32, +c: U32, +l: U32, +h: U32, +p: U32, +k: U32, +head: J.Runs(Ks.Turn.head(), vs, v, xs, y), +hc: S.Vars.has(xs, Ma.Code(), c), +ea: {U32.and(c, 127) == Num(w) : U32}, +mk: Gt.Runs(G.Group.cases(Ma.Ops.all()), Num(w), 0, xs, y, Me.With(U32, xs, G.Goes(), 0, g), y),
  b: Lb.Begins(Me.With(U32, xs, G.Goes(), 0, g), y, l, h, p, k)) -> Turned(vs, v, xs, y, l, h, p, k):
  (+zs, (+run, (st, wk))) = b
  +ys = {Me.With(U32, xs, G.Goes(), 0, g) : Vals()}
  +code = {R.bin(Sh.Bin.and{}, Ma.V(Ma.Code()), Ma.K(127), xs, y, c, 127, Num(w), hc, {==}, Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(c, 127), Num(w), ea)) : R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), xs, y, Num(w))}
  (zs, ((%Equal.sym(Sh.Code, G.Group.turn(), Ks.Seq(Ks.Turn.head(), Gt.Group.sw()), Gt.group.split()) : J.Runs(_, vs, v, zs, y);
      K.trans3(R.End(), R.Run(Ks.Seq(Ks.Turn.head(), Gt.Group.sw()), 0, 0, vs, v), R.Run(Gt.Group.sw(), 0, 0, xs, y), R.Run(Gt.Group.tail(), 0, 0, ys, y), Some{Me.St{zs, y}}, Gt.after(Gt.Group.sw(), vs, v, xs, y, head), Gt.chosen(G.Group.cases(Ma.Ops.all()), Gt.Group.tail(), Num(w), xs, y, ys, y, code, mk), run)),
    (T.sets.then(xs, ys, zs, [G.Goes()], Lb.Begun.vars(), goes(xs, g), st), wk)))

def turned.in(+w: Way, +vs: Vals(), +v: Mm.Buffers, +xs: Vals(), +y: Mm.Buffers, +c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +k: U32, +p: U32, +long: {List.length(&2, U32, xs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +head: J.Runs(Ks.Turn.head(), vs, v, xs, y), f: Fetched(xs, c, w, xl, xh, yl, yh, d, k, p), +ln: Lb.Learns(c, xl, xh, yl, yh, k), m: Marked(w, xs, y)) ->
  Turned(vs, v, xs, y, J.Jump.word(c, xl, yl), J.Jump.word(c, xh, yh), p, k):
  (((+hc, +ea), (+h1, (+h2, (+h3, +h4)))), ((+h5, (+hq, (+hk, +hp))), (+ha, (+hs, +hf)))) = f
  (+g, (+mk, +nz)) = m
  +ys = {Me.With(U32, xs, G.Goes(), 0, g) : Vals()}
  +r = {T.room(xs, long) : Le.Room(xs)}
  +s = {goes(xs, g) : J.Sets(xs, ys, [G.Goes()])}
  +sx = {six(w) : K.P2({U32.is_lt(Num(w), 6) == False{} : Bool}, {U32.is_lt(Num(w), 71) == True{} : Bool})}
  turned.of(w, vs, v, xs, y, g, c, J.Jump.word(c, xl, yl), J.Jump.word(c, xh, yh), p, k, head, hc, ea, mk,
    Lb.begins(ys, y, c, Num(w), g, xl, xh, yl, yh, d, k, p, Jo.long.sets(xs, ys, [G.Goes()], long, s), K.p2.fst({U32.is_lt(Num(w), 6) == False{} : Bool}, {U32.is_lt(Num(w), 71) == True{} : Bool}, sx), K.p2.snd({U32.is_lt(Num(w), 6) == False{} : Bool}, {U32.is_lt(Num(w), 71) == True{} : Bool}, sx),
      (((T.sets.stay(xs, ys, [G.Goes()], Ma.Code(), c, r, {==}, s, hc), ea), (T.sets.stay(xs, ys, [G.Goes()], Ma.XL(), xl, r, {==}, s, h1), (T.sets.stay(xs, ys, [G.Goes()], Ma.XHi(), xh, r, {==}, s, h2), (T.sets.stay(xs, ys, [G.Goes()], Ma.YL(), yl, r, {==}, s, h3), T.sets.stay(xs, ys, [G.Goes()], Ma.YHi(), yh, r, {==}, s, h4))))),
        ((T.sets.stay(xs, ys, [G.Goes()], Ma.PD(), d, r, {==}, s, h5), (T.sets.stay(xs, ys, [G.Goes()], G.Late.var(), 2, r, {==}, s, hq), (T.sets.stay(xs, ys, [G.Goes()], Ma.Left(), k, r, {==}, s, hk), T.sets.stay(xs, ys, [G.Goes()], Ma.Pc(), p, r, {==}, s, hp)))),
          ((Le.with.same(xs, G.Goes(), 0, g, Le.there(xs, G.Goes(), r, {==})), (%Equal.sym(Bool, U32.is_eq(g, 0), False{}, nz) : {Bool.not(_) == True{} : Bool}; {==})), (T.sets.stay(xs, ys, [G.Goes()], G.Again(), 0, r, {==}, s, ha), (T.sets.stay(xs, ys, [G.Goes()], Ma.Sp(), 1, r, {==}, s, hs), T.sets.stay(xs, ys, [G.Goes()], G.Fail(), 0, r, {==}, s, hf)))))), ln))

# LEMMA. n: how many lanes take part
def turn(+w: Way, +vs: Vals(), +v: Mm.Buffers, +xs: Vals(), +y: Mm.Buffers, +c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +k: U32, +p: U32, +n: U32, +long: {List.length(&2, U32, xs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +head: J.Runs(Ks.Turn.head(), vs, v, xs, y), +f: Fetched(xs, c, w, xl, xh, yl, yh, d, k, p), +hq: S.Vars.has(xs, G.Late.var(), 2), +hn: S.Vars.has(xs, G.Vars(), n), +ln: Lb.Learns(c, xl, xh, yl, yh, k)) ->
  Turned(vs, v, xs, y, J.Jump.word(c, xl, yl), J.Jump.word(c, xh, yh), p, k):
  turned.in(w, vs, v, xs, y, c, xl, xh, yl, yh, d, k, p, long, head, f, ln, marked(w, xs, y, T.room(xs, long), n, hn, hq))
