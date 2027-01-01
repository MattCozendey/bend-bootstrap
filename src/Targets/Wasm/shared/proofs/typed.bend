# Facts about Wasm: a check of emitted code
# =========================================
#
# As.typed is a small validator of the code of a function: it computes on code
# with unknown numbers, since it does not look at the numbers of locals and
# globals. As.seen does. The code that passes both is valid (sound, body).

import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/valid.bend as Vd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ./code.bend as C
import ./items.bend as It
import ./valid.bend as V
import ../../../../Shared/f32.bend as F32
import ../flo.bend as Fo
import ./blind.bend as Bl
import ./floats_valid.bend as Fv

# The check
# ---------

# the end of a code: the operands that it leaves, or it does not end
type Out is Data:
  Out.live{vs: List<&2, Bool>}
  Out.dead{}

def when(ok: Bool, r: Maybe<&2, Out>) -> Maybe<&2, Out>:
  match ok:
    case True{}:
      r
    case False{}:
      None{}

# a block that gives one operand of the width w; none
def Ends.one(r: Maybe<&2, Out>, w: Bool) -> Bool:
  match r:
    case Some{Out.live{Con{b, Nil{}}}}:
      V.same(b, w)
    case Some{Out.dead{}}:
      True{}
    case _:
      False{}

def Ends.none(r: Maybe<&2, Out>) -> Bool:
  match r:
    case Some{Out.live{Nil{}}}:
      True{}
    case Some{Out.dead{}}:
      True{}
    case _:
      False{}

# stack-type poppers and end-of-code guard
def Pop.any(vs: List<&2, Bool>, f: Bool -> List<&2, Bool> -> Maybe<&2, Out>) -> Maybe<&2, Out>:
  match vs:
    case Con{b, us}:
      f(b, us)
    case Nil{}:
      None{}

def Pop.is(w: Bool, vs: List<&2, Bool>, f: List<&2, Bool> -> Maybe<&2, Out>) -> Maybe<&2, Out>:
  match w vs:
    case True{} Con{True{}, us}:
      f(us)
    case False{} Con{False{}, us}:
      f(us)
    case _ _:
      None{}

def Pop.is2(w1: Bool, w2: Bool, vs: List<&2, Bool>, f: List<&2, Bool> -> Maybe<&2, Out>) -> Maybe<&2, Out>:
  Pop.is(w1, vs, r => Pop.is(w2, r, f))

def Pop.end(xs: List<&2, C.As>, r: Maybe<&2, Out>) -> Maybe<&2, Out>:
  match xs:
    case Nil{}:
      r
    case Con{_, _}:
      None{}

# a call of a function of the type t, then more
def Call.after(us: Maybe<&2, List<&2, Bool>>, v: Bool, more: List<&2, Bool> -> Maybe<&2, Out>) -> Maybe<&2, Out>:
  match us:
    case Some{rest}:
      more(Con{v, rest})
    case None{}:
      None{}

def Call.typed(t: Maybe<&2, It.Ty>, vs: List<&2, Bool>, more: List<&2, Bool> -> Maybe<&2, Out>) -> Maybe<&2, Out>:
  match t:
    case Some{It.Ty{p, +v}}:
      Call.after(V.Pops(p, v, vs), v, more)
    case None{}:
      None{}

# a tail call of a function of the type t, in one of the width w
def Tail.after(us: Maybe<&2, List<&2, Bool>>) -> Maybe<&2, Out>:
  match us:
    case Some{_}:
      Some{Out.dead{}}
    case None{}:
      None{}

def Tail.typed(t: Maybe<&2, It.Ty>, w: Bool, vs: List<&2, Bool>) -> Maybe<&2, Out>:
  match t:
    case Some{It.Ty{p, +v}}:
      when(V.same(v, w), Tail.after(V.Pops(p, v, vs)))
    case None{}:
      None{}

# what each label takes, the last block first
def Labels() -> Data:
  List<&2, List<&2, Sx.Wasm.Valtype>>

# a branch to a label that takes nothing: that of a loop
def Br.typed(t: Maybe<&2, List<&2, Sx.Wasm.Valtype>>) -> Maybe<&2, Out>:
  match t:
    case Some{Nil{}}:
      Some{Out.dead{}}
    case _:
      None{}

# an operation on floats of two words or one, in a function whose locals are words
def Flo.typed(two: Bool, w: Bool, vs: List<&2, Bool>, more: List<&2, Bool> -> Maybe<&2, Out>) -> Maybe<&2, Out>:
  match two w:
    case True{} True{}:
      Pop.is2(True{}, True{}, vs, us => more(Con{True{}, us}))
    case False{} True{}:
      Pop.is(True{}, vs, us => more(Con{True{}, us}))
    case _ _:
      None{}

# the code xs in a function of the width w, in the blocks lb, from the operands vs
def As.typed(xs: List<&2, C.As>, +n: V.Cn, +w: Bool, +lb: Labels(), vs: List<&2, Bool>) -> Maybe<&2, Out>:
  match xs:
    case Nil{}:
      Some{Out.live{vs}}
    case Con{C.As.op{C.Op.drop{}}, rest}:
      Pop.any(vs, _ => us => As.typed(rest, n, w, lb, us))
    case Con{C.As.op{C.Op.select{}}, rest}:
      Pop.is(False{}, vs, r => Pop.is2(True{}, True{}, r, us => As.typed(rest, n, w, lb, Con{True{}, us})))
    case Con{C.As.op{C.Op.eqz{}}, rest}:
      Pop.is(True{}, vs, us => As.typed(rest, n, w, lb, Con{False{}, us}))
    case Con{C.As.op{C.Op.un{o}}, rest}:
      Pop.is(True{}, vs, us => when(Vd.Wasm.valid.is_unop(Sx.Wasm.Numtype.i64{}, o), As.typed(rest, n, w, lb, Con{True{}, us})))
    case Con{C.As.op{C.Op.bin{o}}, rest}:
      Pop.is2(True{}, True{}, vs, us => when(Vd.Wasm.valid.is_binop(True{}, o), As.typed(rest, n, w, lb, Con{True{}, us})))
    case Con{C.As.op{C.Op.rel{o}}, rest}:
      Pop.is2(True{}, True{}, vs, us => when(Vd.Wasm.valid.is_relop(True{}, o), As.typed(rest, n, w, lb, Con{False{}, us})))
    case Con{C.As.op{C.Op.eqz32{}}, rest}:
      Pop.is(False{}, vs, us => As.typed(rest, n, w, lb, Con{False{}, us}))
    case Con{C.As.op{C.Op.bin32{o}}, rest}:
      Pop.is2(False{}, False{}, vs, us => when(Vd.Wasm.valid.is_binop(True{}, o), As.typed(rest, n, w, lb, Con{False{}, us})))
    case Con{C.As.op{C.Op.rel32{o}}, rest}:
      Pop.is2(False{}, False{}, vs, us => when(Vd.Wasm.valid.is_relop(True{}, o), As.typed(rest, n, w, lb, Con{False{}, us})))
    case Con{C.As.op{C.Op.wrap{}}, rest}:
      Pop.is(True{}, vs, us => As.typed(rest, n, w, lb, Con{False{}, us}))
    case Con{C.As.op{C.Op.extend{_}}, rest}:
      Pop.is(False{}, vs, us => As.typed(rest, n, w, lb, Con{True{}, us}))
    case Con{C.As.op{C.Op.return{}}, rest}:
      Pop.end(rest, Pop.any(vs, b => _ => when(V.same(b, w), Some{Out.dead{}})))
    case Con{C.As.op{C.Op.unreachable{}}, rest}:
      Pop.end(rest, Some{Out.dead{}})
    case Con{C.As.i32{_}, rest}:
      As.typed(rest, n, w, lb, Con{False{}, vs})
    case Con{C.As.i64{_, _}, rest}:
      As.typed(rest, n, w, lb, Con{True{}, vs})
    case Con{C.As.ten{_, _}, rest}:
      As.typed(rest, n, w, lb, Con{True{}, vs})
    case Con{C.As.low{_, _}, rest}:
      As.typed(rest, n, w, lb, Con{True{}, vs})
    case Con{C.As.four{_}, rest}:
      As.typed(rest, n, w, lb, Con{True{}, vs})
    case Con{C.As.mask{_}, rest}:
      As.typed(rest, n, w, lb, Con{True{}, vs})
    case Con{C.As.reg{_}, rest}:
      As.typed(rest, n, w, lb, Con{True{}, vs})
    case Con{C.As.reg_set{_}, rest}:
      Pop.is(True{}, vs, us => As.typed(rest, n, w, lb, us))
    case Con{C.As.load{_}, rest}:
      Pop.is(False{}, vs, us => As.typed(rest, n, w, lb, Con{True{}, us}))
    case Con{C.As.store{_}, rest}:
      Pop.is2(True{}, False{}, vs, us => As.typed(rest, n, w, lb, us))
    case Con{C.As.load8{}, rest}:
      Pop.is(False{}, vs, us => As.typed(rest, n, w, lb, Con{True{}, us}))
    case Con{C.As.store8{}, rest}:
      Pop.is2(True{}, False{}, vs, us => As.typed(rest, n, w, lb, us))
    case Con{C.As.grow{}, rest}:
      Pop.is(False{}, vs, us => As.typed(rest, n, w, lb, Con{False{}, us}))
    case Con{C.As.far_load{}, rest}:
      Pop.is(False{}, vs, us => As.typed(rest, n, w, lb, Con{True{}, us}))
    case Con{C.As.far_store{}, rest}:
      Pop.is2(True{}, False{}, vs, us => As.typed(rest, n, w, lb, us))
    case Con{C.As.far_grow{}, rest}:
      Pop.is(False{}, vs, us => As.typed(rest, n, w, lb, Con{False{}, us}))
    case Con{C.As.get{_}, rest}:
      As.typed(rest, n, w, lb, Con{w, vs})
    case Con{C.As.set{_}, rest}:
      Pop.any(vs, b => us => when(V.same(b, w), As.typed(rest, n, w, lb, us)))
    case Con{C.As.tee{_}, rest}:
      Pop.any(vs, b => us => when(V.same(b, w), As.typed(rest, n, w, lb, Con{w, us})))
    case Con{C.As.call{f}, rest}:
      Call.typed(V.Cn.sig(n, f), vs, r => As.typed(rest, n, w, lb, r))
    case Con{C.As.tail{_, f}, rest}:
      Pop.end(rest, Tail.typed(V.Cn.sig(n, f), w, vs))
    case Con{C.As.goto{t}, rest}:
      Pop.end(rest, Pop.is(False{}, vs, us => Tail.typed(V.Cn.type(n, t), w, us)))
    case Con{C.As.if{a, b}, rest}:
      Pop.is(False{}, vs, us =>
        when(Ends.one(As.typed(a, n, w, Con{[C.i64()], lb}, Nil{}), True{}),
          when(Ends.one(As.typed(b, n, w, Con{[C.i64()], lb}, Nil{}), True{}), As.typed(rest, n, w, lb, Con{True{}, us}))))
    case Con{C.As.when{a}, rest}:
      Pop.is(False{}, vs, us => when(Ends.none(As.typed(a, n, w, Con{Nil{}, lb}, Nil{})), As.typed(rest, n, w, lb, us)))
    case Con{C.As.loop{a}, rest}:
      when(Ends.one(As.typed(a, n, w, Con{Nil{}, lb}, Nil{}), True{}), As.typed(rest, n, w, lb, Con{True{}, vs}))
    case Con{C.As.br{d}, rest}:
      Pop.end(rest, Br.typed(Vd.Wasm.at(List<&2, Sx.Wasm.Valtype>, lb, d)))
    case Con{C.As.flo{o, _}, rest}:
      Flo.typed(F32.Flo.is_two(o), w, vs, r => As.typed(rest, n, w, lb, r))

# the locals and the globals of xs are among k locals and the module's globals
def Reg.seen(i: U32, n: V.Cn) -> Bool:
  match n:
    case V.Cn{_, _, _, _, _, g, _}:
      Nat.is_lt(U32.to_nat(i), g)

def As.seen(xs: List<&2, C.As>, +n: V.Cn, +k: Nat) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{C.As.get{i}, rest}:
      Nat.is_lt(U32.to_nat(i), k) && As.seen(rest, n, k)
    case Con{C.As.set{i}, rest}:
      Nat.is_lt(U32.to_nat(i), k) && As.seen(rest, n, k)
    case Con{C.As.tee{i}, rest}:
      Nat.is_lt(U32.to_nat(i), k) && As.seen(rest, n, k)
    case Con{C.As.flo{_, i}, rest}:
      Nat.is_lt(U32.to_nat(i), k) && As.seen(rest, n, k)
    case Con{C.As.reg{i}, rest}:
      Reg.seen(i, n) && As.seen(rest, n, k)
    case Con{C.As.reg_set{i}, rest}:
      Reg.seen(i, n) && As.seen(rest, n, k)
    case Con{C.As.if{a, b}, rest}:
      As.seen(a, n, k) && (As.seen(b, n, k) && As.seen(rest, n, k))
    case Con{C.As.when{a}, rest}:
      As.seen(a, n, k) && As.seen(rest, n, k)
    case Con{C.As.loop{a}, rest}:
      As.seen(a, n, k) && As.seen(rest, n, k)
    case Con{_, rest}:
      As.seen(rest, n, k)

# What the check means
# --------------------

def Out.stack(t: Out, +w: Bool, k: Nat) -> Vd.Wasm.Stack:
  match t:
    case Out.live{us}:
      V.St(w, us, k)
    case Out.dead{}:
      V.Dead(w, k)

# the validator ends the code xs, from the operands vs, with the stack of t
def Sound(xs: List<&2, C.As>, +n: V.Cn, +w: Bool, +lb: Labels(), vs: List<&2, Bool>, +k: Nat, t: Out) -> Data:
  {V.go(C.As.code(xs, Nil{}), n, w, lb, V.St(w, vs, k)) == Some{Out.stack(t, w, k)} : Maybe<&2, Vd.Wasm.Stack>}

def when.go(ok: Bool, -r: Maybe<&2, Out>, +t: Out, -G: Data, e: {when(ok, r) == Some{t} : Maybe<&2, Out>},
  f: @+h: {ok == True{} : Bool} -> {r == Some{t} : Maybe<&2, Out>} -> G) -> G:
  match ok:
    case True{}:
      f({==}, e)
    case False{}:
      K.none.some(Out, G, t, e)

def pop.any.ok(vs: List<&2, Bool>, -f: Bool -> List<&2, Bool> -> Maybe<&2, Out>, +t: Out, -G: List<&2, Bool> -> Data,
  e: {Pop.any(vs, f) == Some{t} : Maybe<&2, Out>},
  ok: @+b: Bool -> @+us: List<&2, Bool> -> @d: {f(b, us) == Some{t} : Maybe<&2, Out>} -> G(Con{b, us})) -> G(vs):
  match vs:
    case Con{b, us}:
      ok(b, us, e)
    case Nil{}:
      K.none.some(Out, G(Nil{}), t, e)

def pop.is.ok(w: Bool, vs: List<&2, Bool>, -f: List<&2, Bool> -> Maybe<&2, Out>, +t: Out, -G: List<&2, Bool> -> Data,
  e: {Pop.is(w, vs, f) == Some{t} : Maybe<&2, Out>},
  ok: @+us: List<&2, Bool> -> @d: {f(us) == Some{t} : Maybe<&2, Out>} -> G(Con{w, us})) -> G(vs):
  match w vs:
    case True{} Con{True{}, us}:
      ok(us, e)
    case False{} Con{False{}, us}:
      ok(us, e)
    case True{} Nil{}:
      K.none.some(Out, G(Nil{}), t, e)
    case True{} Con{False{}, us}:
      K.none.some(Out, G(Con{False{}, us}), t, e)
    case False{} Nil{}:
      K.none.some(Out, G(Nil{}), t, e)
    case False{} Con{True{}, us}:
      K.none.some(Out, G(Con{True{}, us}), t, e)

def pop.is2.ok(+w1: Bool, +w2: Bool, vs: List<&2, Bool>, -f: List<&2, Bool> -> Maybe<&2, Out>, +t: Out, -G: List<&2, Bool> -> Data,
  e: {Pop.is2(w1, w2, vs, f) == Some{t} : Maybe<&2, Out>},
  ok: @+us: List<&2, Bool> -> @d: {f(us) == Some{t} : Maybe<&2, Out>} -> G(Con{w1, Con{w2, us}})) -> G(vs):
  pop.is.ok(w1, vs, r => Pop.is(w2, r, f), t, G, e, r => e1 => pop.is.ok(w2, r, f, t, u => G(Con{w1, u}), e1, ok))

def pop.end.ok(xs: List<&2, C.As>, -r: Maybe<&2, Out>, +t: Out, -G: List<&2, C.As> -> Data,
  e: {Pop.end(xs, r) == Some{t} : Maybe<&2, Out>},
  ok: @d: {r == Some{t} : Maybe<&2, Out>} -> G(Nil{})) -> G(xs):
  match xs:
    case Nil{}:
      ok(e)
    case Con{x, rest}:
      K.none.some(Out, G(Con{x, rest}), t, e)

# the first instruction, then the rest
def step(-x: Sx.Wasm.Instr, -xs: List<&2, C.As>, +n: V.Cn, +w: Bool, +lb: Labels(), +vs: List<&2, Bool>, +us: List<&2, Bool>, +k: Nat, +t: Out,
  h: {V.go(Con{x, C.As.code(xs, Nil{})}, n, w, lb, V.St(w, vs, k)) == V.go(C.As.code(xs, Nil{}), n, w, lb, V.St(w, us, k)) : Maybe<&2, Vd.Wasm.Stack>},
  g: Sound(xs, n, w, lb, us, k, t)) -> {V.go(Con{x, C.As.code(xs, Nil{})}, n, w, lb, V.St(w, vs, k)) == Some{Out.stack(t, w, k)} : Maybe<&2, Vd.Wasm.Stack>}:
  Equal.trans(Maybe<&2, Vd.Wasm.Stack>, V.go(Con{x, C.As.code(xs, Nil{})}, n, w, lb, V.St(w, vs, k)), V.go(C.As.code(xs, Nil{}), n, w, lb, V.St(w, us, k)), Some{Out.stack(t, w, k)}, h, g)

# the last instruction of a code that does not end
def stop(-x: Sx.Wasm.Instr, +n: V.Cn, +w: Bool, +lb: Labels(), +vs: List<&2, Bool>, +k: Nat, +t: Out,
  h: {V.go(Con{x, Nil{}}, n, w, lb, V.St(w, vs, k)) == V.go(Nil{}, n, w, lb, V.Dead(w, k)) : Maybe<&2, Vd.Wasm.Stack>},
  e: {Some{Out.dead{}} == Some{t} : Maybe<&2, Out>}) -> {V.go(Con{x, Nil{}}, n, w, lb, V.St(w, vs, k)) == Some{Out.stack(t, w, k)} : Maybe<&2, Vd.Wasm.Stack>}:
  %K.some.inj(Out, Out.dead{}, t, e) : {V.go(Con{x, Nil{}}, n, w, lb, V.St(w, vs, k)) == Some{Out.stack(_, w, k)} : Maybe<&2, Vd.Wasm.Stack>}
  h

# Calls
# -----

def call.of(m: Maybe<&2, List<&2, Bool>>, +n: V.Cn, +w: Bool, +lb: Labels(), +vs: List<&2, Bool>, +k: Nat, +t: Out, +f: U32, +rest: List<&2, C.As>, +p: Nat, +v: Bool,
  +h: {V.Cn.sig(n, f) == Some{It.Ty{p, v}} : Maybe<&2, It.Ty>}, +hp: {V.Pops(p, v, vs) == m : Maybe<&2, List<&2, Bool>>},
  e: {Call.after(m, v, r => As.typed(rest, n, w, lb, r)) == Some{t} : Maybe<&2, Out>},
  ih: @us: List<&2, Bool> -> @d: {As.typed(rest, n, w, lb, us) == Some{t} : Maybe<&2, Out>} -> Sound(rest, n, w, lb, us, k, t)) -> Sound(Con{C.As.call{f}, rest}, n, w, lb, vs, k, t):
  match m:
    case Some{+us}:
      step(Sx.Wasm.Instr.call{f}, rest, n, w, lb, vs, Con{v, us}, k, t, V.call(n, w, lb, vs, us, k, C.As.code(rest, Nil{}), f, p, v, h, hp), ih(Con{v, us}, e))
    case None{}:
      K.none.some(Out, Sound(Con{C.As.call{f}, rest}, n, w, lb, vs, k, t), t, e)

def call(s: Maybe<&2, It.Ty>, +n: V.Cn, +w: Bool, +lb: Labels(), +vs: List<&2, Bool>, +k: Nat, +t: Out, +f: U32, +rest: List<&2, C.As>, +h: {V.Cn.sig(n, f) == s : Maybe<&2, It.Ty>},
  e: {Call.typed(s, vs, r => As.typed(rest, n, w, lb, r)) == Some{t} : Maybe<&2, Out>},
  ih: @us: List<&2, Bool> -> @d: {As.typed(rest, n, w, lb, us) == Some{t} : Maybe<&2, Out>} -> Sound(rest, n, w, lb, us, k, t)) -> Sound(Con{C.As.call{f}, rest}, n, w, lb, vs, k, t):
  match s:
    case Some{It.Ty{+p, +v}}:
      call.of(V.Pops(p, v, vs), n, w, lb, vs, k, t, f, rest, p, v, h, {==}, e, ih)
    case None{}:
      K.none.some(Out, Sound(Con{C.As.call{f}, rest}, n, w, lb, vs, k, t), t, e)

def tail.pops(m: Maybe<&2, List<&2, Bool>>, +t: Out, -G: Data, e: {Tail.after(m) == Some{t} : Maybe<&2, Out>},
  ok: @+us: List<&2, Bool> -> {m == Some{us} : Maybe<&2, List<&2, Bool>>} -> {Some{Out.dead{}} == Some{t} : Maybe<&2, Out>} -> G) -> G:
  match m:
    case Some{us}:
      ok(us, {==}, e)
    case None{}:
      K.none.some(Out, G, t, e)

def tail.go(s: Maybe<&2, It.Ty>, +w: Bool, +vs: List<&2, Bool>, +t: Out, -G: Data, e: {Tail.typed(s, w, vs) == Some{t} : Maybe<&2, Out>},
  ok: @+p: Nat -> @+us: List<&2, Bool> -> {s == Some{It.Ty{p, w}} : Maybe<&2, It.Ty>} -> {V.Pops(p, w, vs) == Some{us} : Maybe<&2, List<&2, Bool>>} -> {Some{Out.dead{}} == Some{t} : Maybe<&2, Out>} -> G) -> G:
  match s:
    case Some{It.Ty{+p, +v}}:
      when.go(V.same(v, w), Tail.after(V.Pops(p, v, vs)), t, G, e, gv => er =>
        tail.pops(V.Pops(p, w, vs), t, G,
          (%V.same.eq(v, w, gv) : {Tail.after(V.Pops(p, _, vs)) == Some{t} : Maybe<&2, Out>}; er : {Tail.after(V.Pops(p, w, vs)) == Some{t} : Maybe<&2, Out>}),
          us => hp => ed => ok(p, us, Equal.cong(Bool, Maybe<&2, It.Ty>, x => Some{It.Ty{p, x}}, v, w, V.same.eq(v, w, gv)), hp, ed)))
    case None{}:
      K.none.some(Out, G, t, e)

# Operations on floats
# --------------------

def flo.step(+o: F32.Flo, +i: U32, +n: V.Cn, +lb: Labels(), +k: Nat, +t: Out, +rest: List<&2, C.As>, +two: Bool, +us: List<&2, Bool>,
  h: {F32.Flo.is_two(o) == two : Bool}, hi: V.InLocals(i, k),
  g: Sound(rest, n, True{}, lb, Con{True{}, us}, k, t)) -> Sound(Con{C.As.flo{o, i}, rest}, n, True{}, lb, Fv.Takes(two, us), k, t):
  Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
    V.go(Bl.Is.code(Fo.Flo.code(o), i, C.As.code(rest, Nil{})), n, True{}, lb, V.St(True{}, Fv.Takes(two, us), k)),
    V.go(C.As.code(rest, Nil{}), n, True{}, lb, V.St(True{}, Con{True{}, us}, k)),
    Some{Out.stack(t, True{}, k)},
    (%h : {V.go(Bl.Is.code(Fo.Flo.code(o), i, C.As.code(rest, Nil{})), n, True{}, lb, V.St(True{}, Fv.Takes(_, us), k)) == V.go(C.As.code(rest, Nil{}), n, True{}, lb, V.St(True{}, Con{True{}, us}, k)) : Maybe<&2, Vd.Wasm.Stack>};
     Fv.code(o, n, i, lb, k, us, C.As.code(rest, Nil{}), hi)
     : {V.go(Bl.Is.code(Fo.Flo.code(o), i, C.As.code(rest, Nil{})), n, True{}, lb, V.St(True{}, Fv.Takes(two, us), k)) == V.go(C.As.code(rest, Nil{}), n, True{}, lb, V.St(True{}, Con{True{}, us}, k)) : Maybe<&2, Vd.Wasm.Stack>}),
    g)

def flo(two: Bool, w: Bool, vs: List<&2, Bool>, +o: F32.Flo, +i: U32, +n: V.Cn, +lb: Labels(), +k: Nat, +t: Out, +rest: List<&2, C.As>, h: {F32.Flo.is_two(o) == two : Bool}, hi: V.InLocals(i, k),
  e: {Flo.typed(two, w, vs, r => As.typed(rest, n, w, lb, r)) == Some{t} : Maybe<&2, Out>}, ih: @us: List<&2, Bool> -> @d: {As.typed(rest, n, w, lb, us) == Some{t} : Maybe<&2, Out>} -> Sound(rest, n, w, lb, us, k, t)) ->
  Sound(Con{C.As.flo{o, i}, rest}, n, w, lb, vs, k, t):
  match two w:
    case True{} True{}:
      pop.is2.ok(True{}, True{}, vs, us => As.typed(rest, n, True{}, lb, Con{True{}, us}), t, u => Sound(Con{C.As.flo{o, i}, rest}, n, True{}, lb, u, k, t), e,
        us => d => flo.step(o, i, n, lb, k, t, rest, True{}, us, h, hi, ih(Con{True{}, us}, d)))
    case False{} True{}:
      pop.is.ok(True{}, vs, us => As.typed(rest, n, True{}, lb, Con{True{}, us}), t, u => Sound(Con{C.As.flo{o, i}, rest}, n, True{}, lb, u, k, t), e,
        us => d => flo.step(o, i, n, lb, k, t, rest, False{}, us, h, hi, ih(Con{True{}, us}, d)))
    case True{} False{}:
      K.none.some(Out, Sound(Con{C.As.flo{o, i}, rest}, n, False{}, lb, vs, k, t), t, e)
    case False{} False{}:
      K.none.some(Out, Sound(Con{C.As.flo{o, i}, rest}, n, False{}, lb, vs, k, t), t, e)

# go on from the start of a loop
def br(m: Maybe<&2, List<&2, Sx.Wasm.Valtype>>, +n: V.Cn, +w: Bool, +lb: Labels(), +vs: List<&2, Bool>, +k: Nat, +t: Out, +d: U32, h: {Vd.Wasm.at(List<&2, Sx.Wasm.Valtype>, lb, d) == m : Maybe<&2, List<&2, Sx.Wasm.Valtype>>}, e: {Br.typed(m) == Some{t} : Maybe<&2, Out>}) ->
  Sound([C.As.br{d}], n, w, lb, vs, k, t):
  match m:
    case Some{Nil{}}:
      stop(Sx.Wasm.Instr.br{d}, n, w, lb, vs, k, t, V.br(n, w, lb, vs, k, Nil{}, d, h), e)
    case Some{Con{_, _}}:
      K.none.some(Out, Sound([C.As.br{d}], n, w, lb, vs, k, t), t, e)
    case None{}:
      K.none.some(Out, Sound([C.As.br{d}], n, w, lb, vs, k, t), t, e)

# Blocks
# ------

def block.one.in(r: Maybe<&2, Out>, +a: List<&2, C.As>, +n: V.Cn, +w: Bool, +lb: Labels(), +k: Nat, h: {Ends.one(r, True{}) == True{} : Bool}, e: {As.typed(a, n, w, lb, Nil{}) == r : Maybe<&2, Out>},
  ih: @t: Out -> @d: {As.typed(a, n, w, lb, Nil{}) == Some{t} : Maybe<&2, Out>} -> Sound(a, n, w, lb, Nil{}, k, t)) ->
  {Vd.Wasm.valid.is_end(V.Cx(n, w, lb), V.go(C.As.code(a, Nil{}), n, w, lb, V.St(w, Nil{}, k)), [C.i64()]) == True{} : Bool}:
  match r:
    case Some{Out.live{Con{True{}, Nil{}}}}:
      %Equal.sym(Maybe<&2, Vd.Wasm.Stack>, V.go(C.As.code(a, Nil{}), n, w, lb, V.St(w, Nil{}, k)), Some{V.St(w, [True{}], k)}, ih(Out.live{[True{}]}, e)) :
        {Vd.Wasm.valid.is_end(V.Cx(n, w, lb), _, [C.i64()]) == True{} : Bool}
      {==}
    case Some{Out.dead{}}:
      %Equal.sym(Maybe<&2, Vd.Wasm.Stack>, V.go(C.As.code(a, Nil{}), n, w, lb, V.St(w, Nil{}, k)), Some{V.Dead(w, k)}, ih(Out.dead{}, e)) :
        {Vd.Wasm.valid.is_end(V.Cx(n, w, lb), _, [C.i64()]) == True{} : Bool}
      {==}
    case Some{Out.live{Nil{}}}:
      K.ff({Vd.Wasm.valid.is_end(V.Cx(n, w, lb), V.go(C.As.code(a, Nil{}), n, w, lb, V.St(w, Nil{}, k)), [C.i64()]) == True{} : Bool}, h)
    case Some{Out.live{Con{False{}, Nil{}}}}:
      K.ff({Vd.Wasm.valid.is_end(V.Cx(n, w, lb), V.go(C.As.code(a, Nil{}), n, w, lb, V.St(w, Nil{}, k)), [C.i64()]) == True{} : Bool}, h)
    case Some{Out.live{Con{_, Con{_, _}}}}:
      K.ff({Vd.Wasm.valid.is_end(V.Cx(n, w, lb), V.go(C.As.code(a, Nil{}), n, w, lb, V.St(w, Nil{}, k)), [C.i64()]) == True{} : Bool}, h)
    case None{}:
      K.ff({Vd.Wasm.valid.is_end(V.Cx(n, w, lb), V.go(C.As.code(a, Nil{}), n, w, lb, V.St(w, Nil{}, k)), [C.i64()]) == True{} : Bool}, h)

def block.none(r: Maybe<&2, Out>, +a: List<&2, C.As>, +n: V.Cn, +w: Bool, +lb: Labels(), +k: Nat, h: {Ends.none(r) == True{} : Bool}, e: {As.typed(a, n, w, Con{Nil{}, lb}, Nil{}) == r : Maybe<&2, Out>},
  ih: @t: Out -> @d: {As.typed(a, n, w, Con{Nil{}, lb}, Nil{}) == Some{t} : Maybe<&2, Out>} -> Sound(a, n, w, Con{Nil{}, lb}, Nil{}, k, t)) -> {V.Block(C.As.code(a, Nil{}), n, w, lb, k, Nil{}) == True{} : Bool}:
  match r:
    case Some{Out.live{Nil{}}}:
      %Equal.sym(Maybe<&2, Vd.Wasm.Stack>, V.go(C.As.code(a, Nil{}), n, w, Con{Nil{}, lb}, V.St(w, Nil{}, k)), Some{V.St(w, Nil{}, k)}, ih(Out.live{Nil{}}, e)) :
        {Vd.Wasm.valid.is_end(V.Cx(n, w, Con{Nil{}, lb}), _, Nil{}) == True{} : Bool}
      {==}
    case Some{Out.dead{}}:
      %Equal.sym(Maybe<&2, Vd.Wasm.Stack>, V.go(C.As.code(a, Nil{}), n, w, Con{Nil{}, lb}, V.St(w, Nil{}, k)), Some{V.Dead(w, k)}, ih(Out.dead{}, e)) :
        {Vd.Wasm.valid.is_end(V.Cx(n, w, Con{Nil{}, lb}), _, Nil{}) == True{} : Bool}
      {==}
    case Some{Out.live{Con{_, _}}}:
      K.ff({V.Block(C.As.code(a, Nil{}), n, w, lb, k, Nil{}) == True{} : Bool}, h)
    case None{}:
      K.ff({V.Block(C.As.code(a, Nil{}), n, w, lb, k, Nil{}) == True{} : Bool}, h)

def reg.in(n: V.Cn, +i: U32, h: {Reg.seen(i, n) == True{} : Bool}) -> V.InGlobals(i, n):
  match n:
    case V.Cn{_, _, _, _, _, _, _}:
      h

# a local.set, local.tee, or return of an operand as wide as the locals
def set(+b: Bool, +n: V.Cn, +w: Bool, +lb: Labels(), +vs: List<&2, Bool>, +k: Nat, +r: V.Code(), +i: U32, +h: V.InLocals(i, k), g: {V.same(b, w) == True{} : Bool}) ->
  {V.go(Con{Sx.Wasm.Instr.local_set{i}, r}, n, w, lb, V.St(w, Con{b, vs}, k)) == V.go(r, n, w, lb, V.St(w, vs, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  %Equal.sym(Bool, b, w, V.same.eq(b, w, g)) : {V.go(Con{Sx.Wasm.Instr.local_set{i}, r}, n, w, lb, V.St(w, Con{_, vs}, k)) == V.go(r, n, w, lb, V.St(w, vs, k)) : Maybe<&2, Vd.Wasm.Stack>}
  V.set(i, n, w, lb, vs, k, r, h)

def tee(+b: Bool, +n: V.Cn, +w: Bool, +lb: Labels(), +vs: List<&2, Bool>, +k: Nat, +r: V.Code(), +i: U32, +h: V.InLocals(i, k), g: {V.same(b, w) == True{} : Bool}) ->
  {V.go(Con{Sx.Wasm.Instr.local_tee{i}, r}, n, w, lb, V.St(w, Con{b, vs}, k)) == V.go(r, n, w, lb, V.St(w, Con{w, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  %Equal.sym(Bool, b, w, V.same.eq(b, w, g)) : {V.go(Con{Sx.Wasm.Instr.local_tee{i}, r}, n, w, lb, V.St(w, Con{_, vs}, k)) == V.go(r, n, w, lb, V.St(w, Con{w, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}
  V.tee(i, n, w, lb, vs, k, r, h)

def ret(+b: Bool, +n: V.Cn, +w: Bool, +lb: Labels(), +vs: List<&2, Bool>, +k: Nat, g: {V.same(b, w) == True{} : Bool}) ->
  {V.go([C.Op.instr(C.Op.return{})], n, w, lb, V.St(w, Con{b, vs}, k)) == V.go(Nil{}, n, w, lb, V.Dead(w, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  %Equal.sym(Bool, b, w, V.same.eq(b, w, g)) : {V.go([C.Op.instr(C.Op.return{})], n, w, lb, V.St(w, Con{_, vs}, k)) == V.go(Nil{}, n, w, lb, V.Dead(w, k)) : Maybe<&2, Vd.Wasm.Stack>}
  V.ret(n, w, lb, vs, k, Nil{})

# All of it
# ---------

# the validator agrees with the check
def sound(xs: List<&2, C.As>, +n: V.Cn, +w: Bool, +lb: Labels(), +vs: List<&2, Bool>, +k: Nat, +t: Out, +hs: {As.seen(xs, n, k) == True{} : Bool}, +e: {As.typed(xs, n, w, lb, vs) == Some{t} : Maybe<&2, Out>}) -> Sound(xs, n, w, lb, vs, k, t):
  match xs:
    case Nil{}:
      %K.some.inj(Out, Out.live{vs}, t, e) : {V.go(Nil{}, n, w, lb, V.St(w, vs, k)) == Some{Out.stack(_, w, k)} : Maybe<&2, Vd.Wasm.Stack>}
      {==}
    case Con{C.As.op{C.Op.drop{}}, +rest}:
      pop.any.ok(vs, _ => us => As.typed(rest, n, w, lb, us), t, u => Sound(Con{C.As.op{C.Op.drop{}}, rest}, n, w, lb, u, k, t), e,
        b => us => d => step(C.Op.instr(C.Op.drop{}), rest, n, w, lb, Con{b, us}, us, k, t, V.drop(b, n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, us, k, t, hs, d)))
    case Con{C.As.op{C.Op.select{}}, +rest}:
      pop.is.ok(False{}, vs, r => Pop.is2(True{}, True{}, r, us => As.typed(rest, n, w, lb, Con{True{}, us})), t, u => Sound(Con{C.As.op{C.Op.select{}}, rest}, n, w, lb, u, k, t), e,
        r => e1 => pop.is2.ok(True{}, True{}, r, us => As.typed(rest, n, w, lb, Con{True{}, us}), t, u => Sound(Con{C.As.op{C.Op.select{}}, rest}, n, w, lb, Con{False{}, u}, k, t), e1,
          us => d => step(C.Op.instr(C.Op.select{}), rest, n, w, lb, Con{False{}, Con{True{}, Con{True{}, us}}}, Con{True{}, us}, k, t, V.select(n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{True{}, us}, k, t, hs, d))))
    case Con{C.As.op{C.Op.eqz{}}, +rest}:
      pop.is.ok(True{}, vs, us => As.typed(rest, n, w, lb, Con{False{}, us}), t, u => Sound(Con{C.As.op{C.Op.eqz{}}, rest}, n, w, lb, u, k, t), e,
        us => d => step(C.Op.instr(C.Op.eqz{}), rest, n, w, lb, Con{True{}, us}, Con{False{}, us}, k, t, V.eqz(n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{False{}, us}, k, t, hs, d)))
    case Con{C.As.op{C.Op.un{+o}}, +rest}:
      pop.is.ok(True{}, vs, us => when(Vd.Wasm.valid.is_unop(Sx.Wasm.Numtype.i64{}, o), As.typed(rest, n, w, lb, Con{True{}, us})), t, u => Sound(Con{C.As.op{C.Op.un{o}}, rest}, n, w, lb, u, k, t), e,
        us => d => when.go(Vd.Wasm.valid.is_unop(Sx.Wasm.Numtype.i64{}, o), As.typed(rest, n, w, lb, Con{True{}, us}), t, Sound(Con{C.As.op{C.Op.un{o}}, rest}, n, w, lb, Con{True{}, us}, k, t), d,
          ok => dr => step(C.Op.instr(C.Op.un{o}), rest, n, w, lb, Con{True{}, us}, Con{True{}, us}, k, t, V.un(o, n, w, lb, us, k, C.As.code(rest, Nil{}), ok), sound(rest, n, w, lb, Con{True{}, us}, k, t, hs, dr))))
    case Con{C.As.op{C.Op.bin{+o}}, +rest}:
      pop.is2.ok(True{}, True{}, vs, us => when(Vd.Wasm.valid.is_binop(True{}, o), As.typed(rest, n, w, lb, Con{True{}, us})), t, u => Sound(Con{C.As.op{C.Op.bin{o}}, rest}, n, w, lb, u, k, t), e,
        us => d => when.go(Vd.Wasm.valid.is_binop(True{}, o), As.typed(rest, n, w, lb, Con{True{}, us}), t, Sound(Con{C.As.op{C.Op.bin{o}}, rest}, n, w, lb, Con{True{}, Con{True{}, us}}, k, t), d,
          ok => dr => step(C.Op.instr(C.Op.bin{o}), rest, n, w, lb, Con{True{}, Con{True{}, us}}, Con{True{}, us}, k, t, V.bin(o, n, w, lb, us, k, C.As.code(rest, Nil{}), ok), sound(rest, n, w, lb, Con{True{}, us}, k, t, hs, dr))))
    case Con{C.As.op{C.Op.rel{+o}}, +rest}:
      pop.is2.ok(True{}, True{}, vs, us => when(Vd.Wasm.valid.is_relop(True{}, o), As.typed(rest, n, w, lb, Con{False{}, us})), t, u => Sound(Con{C.As.op{C.Op.rel{o}}, rest}, n, w, lb, u, k, t), e,
        us => d => when.go(Vd.Wasm.valid.is_relop(True{}, o), As.typed(rest, n, w, lb, Con{False{}, us}), t, Sound(Con{C.As.op{C.Op.rel{o}}, rest}, n, w, lb, Con{True{}, Con{True{}, us}}, k, t), d,
          ok => dr => step(C.Op.instr(C.Op.rel{o}), rest, n, w, lb, Con{True{}, Con{True{}, us}}, Con{False{}, us}, k, t, V.rel(o, n, w, lb, us, k, C.As.code(rest, Nil{}), ok), sound(rest, n, w, lb, Con{False{}, us}, k, t, hs, dr))))
    case Con{C.As.op{C.Op.eqz32{}}, +rest}:
      pop.is.ok(False{}, vs, us => As.typed(rest, n, w, lb, Con{False{}, us}), t, u => Sound(Con{C.As.op{C.Op.eqz32{}}, rest}, n, w, lb, u, k, t), e,
        us => d => step(C.Op.instr(C.Op.eqz32{}), rest, n, w, lb, Con{False{}, us}, Con{False{}, us}, k, t, V.eqz32(n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{False{}, us}, k, t, hs, d)))
    case Con{C.As.op{C.Op.bin32{+o}}, +rest}:
      pop.is2.ok(False{}, False{}, vs, us => when(Vd.Wasm.valid.is_binop(True{}, o), As.typed(rest, n, w, lb, Con{False{}, us})), t, u => Sound(Con{C.As.op{C.Op.bin32{o}}, rest}, n, w, lb, u, k, t), e,
        us => d => when.go(Vd.Wasm.valid.is_binop(True{}, o), As.typed(rest, n, w, lb, Con{False{}, us}), t, Sound(Con{C.As.op{C.Op.bin32{o}}, rest}, n, w, lb, Con{False{}, Con{False{}, us}}, k, t), d,
          ok => dr => step(C.Op.instr(C.Op.bin32{o}), rest, n, w, lb, Con{False{}, Con{False{}, us}}, Con{False{}, us}, k, t, V.bin32(o, n, w, lb, us, k, C.As.code(rest, Nil{}), ok), sound(rest, n, w, lb, Con{False{}, us}, k, t, hs, dr))))
    case Con{C.As.op{C.Op.rel32{+o}}, +rest}:
      pop.is2.ok(False{}, False{}, vs, us => when(Vd.Wasm.valid.is_relop(True{}, o), As.typed(rest, n, w, lb, Con{False{}, us})), t, u => Sound(Con{C.As.op{C.Op.rel32{o}}, rest}, n, w, lb, u, k, t), e,
        us => d => when.go(Vd.Wasm.valid.is_relop(True{}, o), As.typed(rest, n, w, lb, Con{False{}, us}), t, Sound(Con{C.As.op{C.Op.rel32{o}}, rest}, n, w, lb, Con{False{}, Con{False{}, us}}, k, t), d,
          ok => dr => step(C.Op.instr(C.Op.rel32{o}), rest, n, w, lb, Con{False{}, Con{False{}, us}}, Con{False{}, us}, k, t, V.rel32(o, n, w, lb, us, k, C.As.code(rest, Nil{}), ok), sound(rest, n, w, lb, Con{False{}, us}, k, t, hs, dr))))
    case Con{C.As.op{C.Op.wrap{}}, +rest}:
      pop.is.ok(True{}, vs, us => As.typed(rest, n, w, lb, Con{False{}, us}), t, u => Sound(Con{C.As.op{C.Op.wrap{}}, rest}, n, w, lb, u, k, t), e,
        us => d => step(C.Op.instr(C.Op.wrap{}), rest, n, w, lb, Con{True{}, us}, Con{False{}, us}, k, t, V.wrap(n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{False{}, us}, k, t, hs, d)))
    case Con{C.As.op{C.Op.extend{+s}}, +rest}:
      pop.is.ok(False{}, vs, us => As.typed(rest, n, w, lb, Con{True{}, us}), t, u => Sound(Con{C.As.op{C.Op.extend{s}}, rest}, n, w, lb, u, k, t), e,
        us => d => step(C.Op.instr(C.Op.extend{s}), rest, n, w, lb, Con{False{}, us}, Con{True{}, us}, k, t, V.extend(s, n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{True{}, us}, k, t, hs, d)))
    case Con{C.As.op{C.Op.return{}}, +rest}:
      pop.end.ok(rest, Pop.any(vs, b => _ => when(V.same(b, w), Some{Out.dead{}})), t, r => Sound(Con{C.As.op{C.Op.return{}}, r}, n, w, lb, vs, k, t), e,
        e1 => pop.any.ok(vs, b => _ => when(V.same(b, w), Some{Out.dead{}}), t, u => Sound([C.As.op{C.Op.return{}}], n, w, lb, u, k, t), e1,
          b => us => e2 => when.go(V.same(b, w), Some{Out.dead{}}, t, Sound([C.As.op{C.Op.return{}}], n, w, lb, Con{b, us}, k, t), e2,
            ok => ed => stop(C.Op.instr(C.Op.return{}), n, w, lb, Con{b, us}, k, t, ret(b, n, w, lb, us, k, ok), ed))))
    case Con{C.As.op{C.Op.unreachable{}}, +rest}:
      pop.end.ok(rest, Some{Out.dead{}}, t, r => Sound(Con{C.As.op{C.Op.unreachable{}}, r}, n, w, lb, vs, k, t), e,
        ed => stop(C.Op.instr(C.Op.unreachable{}), n, w, lb, vs, k, t, V.unreachable(n, w, lb, vs, k, Nil{}), ed))
    case Con{C.As.i32{+x}, +rest}:
      step(Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{x}}, rest, n, w, lb, vs, Con{False{}, vs}, k, t, V.const32(x, n, w, lb, vs, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{False{}, vs}, k, t, hs, e))
    case Con{C.As.i64{+hi, +lo}, +rest}:
      step(Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(hi, lo)}}, rest, n, w, lb, vs, Con{True{}, vs}, k, t, V.const64(H.W64(hi, lo), n, w, lb, vs, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{True{}, vs}, k, t, hs, e))
    case Con{C.As.ten{+hi, +lo}, +rest}:
      step(Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(hi, lo)}}, rest, n, w, lb, vs, Con{True{}, vs}, k, t, V.const64(H.W64(hi, lo), n, w, lb, vs, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{True{}, vs}, k, t, hs, e))
    case Con{C.As.low{+hi, +lo}, +rest}:
      step(Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(hi, lo)}}, rest, n, w, lb, vs, Con{True{}, vs}, k, t, V.const64(H.W64(hi, lo), n, w, lb, vs, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{True{}, vs}, k, t, hs, e))
    case Con{C.As.four{+x}, +rest}:
      step(Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(0, x)}}, rest, n, w, lb, vs, Con{True{}, vs}, k, t, V.const64(H.W64(0, x), n, w, lb, vs, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{True{}, vs}, k, t, hs, e))
    case Con{C.As.mask{+m}, +rest}:
      step(Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{C.Mask.word(m)}}, rest, n, w, lb, vs, Con{True{}, vs}, k, t, V.const64(C.Mask.word(m), n, w, lb, vs, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{True{}, vs}, k, t, hs, e))
    case Con{C.As.reg{+i}, +rest}:
      step(Sx.Wasm.Instr.global_get{i}, rest, n, w, lb, vs, Con{True{}, vs}, k, t, V.reg(i, n, w, lb, vs, k, C.As.code(rest, Nil{}), reg.in(n, i, K.and.l(Reg.seen(i, n), As.seen(rest, n, k), hs))), sound(rest, n, w, lb, Con{True{}, vs}, k, t, K.and.r(Reg.seen(i, n), As.seen(rest, n, k), hs), e))
    case Con{C.As.reg_set{+i}, +rest}:
      pop.is.ok(True{}, vs, us => As.typed(rest, n, w, lb, us), t, u => Sound(Con{C.As.reg_set{i}, rest}, n, w, lb, u, k, t), e,
        us => d => step(Sx.Wasm.Instr.global_set{i}, rest, n, w, lb, Con{True{}, us}, us, k, t, V.reg_set(i, n, w, lb, us, k, C.As.code(rest, Nil{}), reg.in(n, i, K.and.l(Reg.seen(i, n), As.seen(rest, n, k), hs))), sound(rest, n, w, lb, us, k, t, K.and.r(Reg.seen(i, n), As.seen(rest, n, k), hs), d)))
    case Con{C.As.load{+o}, +rest}:
      pop.is.ok(False{}, vs, us => As.typed(rest, n, w, lb, Con{True{}, us}), t, u => Sound(Con{C.As.load{o}, rest}, n, w, lb, u, k, t), e,
        us => d => step(Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(o)}, rest, n, w, lb, Con{False{}, us}, Con{True{}, us}, k, t, V.load(o, n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{True{}, us}, k, t, hs, d)))
    case Con{C.As.store{+o}, +rest}:
      pop.is2.ok(True{}, False{}, vs, us => As.typed(rest, n, w, lb, us), t, u => Sound(Con{C.As.store{o}, rest}, n, w, lb, u, k, t), e,
        us => d => step(Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(o)}, rest, n, w, lb, Con{True{}, Con{False{}, us}}, us, k, t, V.store(o, n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, us, k, t, hs, d)))
    case Con{C.As.load8{}, +rest}:
      pop.is.ok(False{}, vs, us => As.typed(rest, n, w, lb, Con{True{}, us}), t, u => Sound(Con{C.As.load8{}, rest}, n, w, lb, u, k, t), e,
        us => d => step(Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{8n, False{}}}, C.arg1()}, rest, n, w, lb, Con{False{}, us}, Con{True{}, us}, k, t, V.load8(n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{True{}, us}, k, t, hs, d)))
    case Con{C.As.store8{}, +rest}:
      pop.is2.ok(True{}, False{}, vs, us => As.typed(rest, n, w, lb, us), t, u => Sound(Con{C.As.store8{}, rest}, n, w, lb, u, k, t), e,
        us => d => step(Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{8n}, C.arg1()}, rest, n, w, lb, Con{True{}, Con{False{}, us}}, us, k, t, V.store8(n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, us, k, t, hs, d)))
    case Con{C.As.grow{}, +rest}:
      pop.is.ok(False{}, vs, us => As.typed(rest, n, w, lb, Con{False{}, us}), t, u => Sound(Con{C.As.grow{}, rest}, n, w, lb, u, k, t), e,
        us => d => step(Sx.Wasm.Instr.memory_grow{0}, rest, n, w, lb, Con{False{}, us}, Con{False{}, us}, k, t, V.grow(n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{False{}, us}, k, t, hs, d)))
    case Con{C.As.far_load{}, +rest}:
      pop.is.ok(False{}, vs, us => As.typed(rest, n, w, lb, Con{True{}, us}), t, u => Sound(Con{C.As.far_load{}, rest}, n, w, lb, u, k, t), e,
        us => d => step(Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, rest, n, w, lb, Con{False{}, us}, Con{True{}, us}, k, t, V.far_load(n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{True{}, us}, k, t, hs, d)))
    case Con{C.As.far_store{}, +rest}:
      pop.is2.ok(True{}, False{}, vs, us => As.typed(rest, n, w, lb, us), t, u => Sound(Con{C.As.far_store{}, rest}, n, w, lb, u, k, t), e,
        us => d => step(Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, rest, n, w, lb, Con{True{}, Con{False{}, us}}, us, k, t, V.far_store(n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, us, k, t, hs, d)))
    case Con{C.As.far_grow{}, +rest}:
      pop.is.ok(False{}, vs, us => As.typed(rest, n, w, lb, Con{False{}, us}), t, u => Sound(Con{C.As.far_grow{}, rest}, n, w, lb, u, k, t), e,
        us => d => step(Sx.Wasm.Instr.memory_grow{1}, rest, n, w, lb, Con{False{}, us}, Con{False{}, us}, k, t, V.far_grow(n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{False{}, us}, k, t, hs, d)))
    case Con{C.As.get{+i}, +rest}:
      step(Sx.Wasm.Instr.local_get{i}, rest, n, w, lb, vs, Con{w, vs}, k, t, V.get(i, n, w, lb, vs, k, C.As.code(rest, Nil{}), K.and.l(Nat.is_lt(U32.to_nat(i), k), As.seen(rest, n, k), hs)),
        sound(rest, n, w, lb, Con{w, vs}, k, t, K.and.r(Nat.is_lt(U32.to_nat(i), k), As.seen(rest, n, k), hs), e))
    case Con{C.As.set{+i}, +rest}:
      pop.any.ok(vs, b => us => when(V.same(b, w), As.typed(rest, n, w, lb, us)), t, u => Sound(Con{C.As.set{i}, rest}, n, w, lb, u, k, t), e,
        b => us => d => when.go(V.same(b, w), As.typed(rest, n, w, lb, us), t, Sound(Con{C.As.set{i}, rest}, n, w, lb, Con{b, us}, k, t), d,
          ok => dr => step(Sx.Wasm.Instr.local_set{i}, rest, n, w, lb, Con{b, us}, us, k, t, set(b, n, w, lb, us, k, C.As.code(rest, Nil{}), i, K.and.l(Nat.is_lt(U32.to_nat(i), k), As.seen(rest, n, k), hs), ok),
            sound(rest, n, w, lb, us, k, t, K.and.r(Nat.is_lt(U32.to_nat(i), k), As.seen(rest, n, k), hs), dr))))
    case Con{C.As.tee{+i}, +rest}:
      pop.any.ok(vs, b => us => when(V.same(b, w), As.typed(rest, n, w, lb, Con{w, us})), t, u => Sound(Con{C.As.tee{i}, rest}, n, w, lb, u, k, t), e,
        b => us => d => when.go(V.same(b, w), As.typed(rest, n, w, lb, Con{w, us}), t, Sound(Con{C.As.tee{i}, rest}, n, w, lb, Con{b, us}, k, t), d,
          ok => dr => step(Sx.Wasm.Instr.local_tee{i}, rest, n, w, lb, Con{b, us}, Con{w, us}, k, t, tee(b, n, w, lb, us, k, C.As.code(rest, Nil{}), i, K.and.l(Nat.is_lt(U32.to_nat(i), k), As.seen(rest, n, k), hs), ok),
            sound(rest, n, w, lb, Con{w, us}, k, t, K.and.r(Nat.is_lt(U32.to_nat(i), k), As.seen(rest, n, k), hs), dr))))
    case Con{C.As.call{+f}, +rest}:
      call(V.Cn.sig(n, f), n, w, lb, vs, k, t, f, rest, {==}, e, r => d => sound(rest, n, w, lb, r, k, t, hs, d))
    case Con{C.As.tail{+y, +f}, +rest}:
      pop.end.ok(rest, Tail.typed(V.Cn.sig(n, f), w, vs), t, r => Sound(Con{C.As.tail{y, f}, r}, n, w, lb, vs, k, t), e,
        e1 => tail.go(V.Cn.sig(n, f), w, vs, t, Sound([C.As.tail{y, f}], n, w, lb, vs, k, t), e1,
          p => us => h => hp => ed => stop(Sx.Wasm.Instr.return_call{f}, n, w, lb, vs, k, t, V.tail(n, w, lb, vs, us, k, Nil{}, f, p, h, hp), ed)))
    case Con{C.As.goto{+y}, +rest}:
      pop.end.ok(rest, Pop.is(False{}, vs, us => Tail.typed(V.Cn.type(n, y), w, us)), t, r => Sound(Con{C.As.goto{y}, r}, n, w, lb, vs, k, t), e,
        e1 => pop.is.ok(False{}, vs, us => Tail.typed(V.Cn.type(n, y), w, us), t, u => Sound([C.As.goto{y}], n, w, lb, u, k, t), e1,
          us => e2 => tail.go(V.Cn.type(n, y), w, us, t, Sound([C.As.goto{y}], n, w, lb, Con{False{}, us}, k, t), e2,
            p => qs => h => hp => ed => stop(Sx.Wasm.Instr.return_call_indirect{0, y}, n, w, lb, Con{False{}, us}, k, t, V.goto(n, w, lb, us, qs, k, Nil{}, y, p, h, hp), ed))))
    case Con{C.As.if{+a, +b}, +rest}:
      +oa = Ends.one(As.typed(a, n, w, Con{[C.i64()], lb}, Nil{}), True{})
      +ob = Ends.one(As.typed(b, n, w, Con{[C.i64()], lb}, Nil{}), True{})
      +h2 = K.and.r(As.seen(a, n, k), Bool.and(As.seen(b, n, k), As.seen(rest, n, k)), hs)
      pop.is.ok(False{}, vs, us => when(oa, when(ob, As.typed(rest, n, w, lb, Con{True{}, us}))), t, u => Sound(Con{C.As.if{a, b}, rest}, n, w, lb, u, k, t), e,
        us => d1 => when.go(oa, when(ob, As.typed(rest, n, w, lb, Con{True{}, us})), t, Sound(Con{C.As.if{a, b}, rest}, n, w, lb, Con{False{}, us}, k, t), d1,
          ha => d2 => when.go(ob, As.typed(rest, n, w, lb, Con{True{}, us}), t, Sound(Con{C.As.if{a, b}, rest}, n, w, lb, Con{False{}, us}, k, t), d2,
            hb => dr => step(Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.value{C.i64()}, C.As.code(a, Nil{}), C.As.code(b, Nil{})}, rest, n, w, lb, Con{False{}, us}, Con{True{}, us}, k, t,
              V.if(n, w, lb, us, k, C.As.code(rest, Nil{}), C.As.code(a, Nil{}), C.As.code(b, Nil{}),
                block.one.in(As.typed(a, n, w, Con{[C.i64()], lb}, Nil{}), a, n, w, Con{[C.i64()], lb}, k, ha, {==}, u => d => sound(a, n, w, Con{[C.i64()], lb}, Nil{}, k, u, K.and.l(As.seen(a, n, k), Bool.and(As.seen(b, n, k), As.seen(rest, n, k)), hs), d)),
                block.one.in(As.typed(b, n, w, Con{[C.i64()], lb}, Nil{}), b, n, w, Con{[C.i64()], lb}, k, hb, {==}, u => d => sound(b, n, w, Con{[C.i64()], lb}, Nil{}, k, u, K.and.l(As.seen(b, n, k), As.seen(rest, n, k), h2), d))),
              sound(rest, n, w, lb, Con{True{}, us}, k, t, K.and.r(As.seen(b, n, k), As.seen(rest, n, k), h2), dr)))))
    case Con{C.As.when{+a}, +rest}:
      +oa = Ends.none(As.typed(a, n, w, Con{Nil{}, lb}, Nil{}))
      pop.is.ok(False{}, vs, us => when(oa, As.typed(rest, n, w, lb, us)), t, u => Sound(Con{C.As.when{a}, rest}, n, w, lb, u, k, t), e,
        us => d1 => when.go(oa, As.typed(rest, n, w, lb, us), t, Sound(Con{C.As.when{a}, rest}, n, w, lb, Con{False{}, us}, k, t), d1,
          ha => dr => step(Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, C.As.code(a, Nil{}), Nil{}}, rest, n, w, lb, Con{False{}, us}, us, k, t,
            V.when(n, w, lb, us, k, C.As.code(rest, Nil{}), C.As.code(a, Nil{}),
              block.none(As.typed(a, n, w, Con{Nil{}, lb}, Nil{}), a, n, w, lb, k, ha, {==}, u => d => sound(a, n, w, Con{Nil{}, lb}, Nil{}, k, u, K.and.l(As.seen(a, n, k), As.seen(rest, n, k), hs), d))),
            sound(rest, n, w, lb, us, k, t, K.and.r(As.seen(a, n, k), As.seen(rest, n, k), hs), dr))))
    case Con{C.As.loop{+a}, +rest}:
      +oa = Ends.one(As.typed(a, n, w, Con{Nil{}, lb}, Nil{}), True{})
      when.go(oa, As.typed(rest, n, w, lb, Con{True{}, vs}), t, Sound(Con{C.As.loop{a}, rest}, n, w, lb, vs, k, t), e,
        ha => dr => step(Sx.Wasm.Instr.loop{Sx.Wasm.Blocktype.value{C.i64()}, C.As.code(a, Nil{})}, rest, n, w, lb, vs, Con{True{}, vs}, k, t,
          V.loop(n, w, lb, vs, k, C.As.code(rest, Nil{}), C.As.code(a, Nil{}),
            block.one.in(As.typed(a, n, w, Con{Nil{}, lb}, Nil{}), a, n, w, Con{Nil{}, lb}, k, ha, {==}, u => d => sound(a, n, w, Con{Nil{}, lb}, Nil{}, k, u, K.and.l(As.seen(a, n, k), As.seen(rest, n, k), hs), d))),
          sound(rest, n, w, lb, Con{True{}, vs}, k, t, K.and.r(As.seen(a, n, k), As.seen(rest, n, k), hs), dr)))
    case Con{C.As.flo{+o, +i}, +rest}:
      flo(F32.Flo.is_two(o), w, vs, o, i, n, lb, k, t, rest, {==}, K.and.l(Nat.is_lt(U32.to_nat(i), k), As.seen(rest, n, k), hs), e, r => d => sound(rest, n, w, lb, r, k, t, K.and.r(Nat.is_lt(U32.to_nat(i), k), As.seen(rest, n, k), hs), d))
    case Con{C.As.br{+d}, +rest}:
      pop.end.ok(rest, Br.typed(Vd.Wasm.at(List<&2, Sx.Wasm.Valtype>, lb, d)), t, r => Sound(Con{C.As.br{d}, r}, n, w, lb, vs, k, t), e,
        ed => br(Vd.Wasm.at(List<&2, Sx.Wasm.Valtype>, lb, d), n, w, lb, vs, k, t, d, {==}, ed))
