# Facts about Wasm: a check of emitted code
# =========================================
#
# As.typed is a small validator of the code of a function: it computes on code
# with unknown numbers, since it does not look at the numbers of locals and
# globals. As.seen does. The code that passes both is valid (sound, body).

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/valid.bend as Vd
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
  match two w vs:
    case True{} True{} Con{True{}, Con{True{}, us}}:
      more(Con{True{}, us})
    case False{} True{} Con{True{}, us}:
      more(Con{True{}, us})
    case _ _ _:
      None{}

# the code xs in a function of the width w, in the blocks lb, from the operands vs
def As.typed(xs: List<&2, C.As>, +n: V.Cn, +w: Bool, +lb: Labels(), vs: List<&2, Bool>) -> Maybe<&2, Out>:
  match xs vs:
    case Nil{} us:
      Some{Out.live{us}}
    case Con{C.As.op{C.Op.drop{}}, rest} Con{_, us}:
      As.typed(rest, n, w, lb, us)
    case Con{C.As.op{C.Op.select{}}, rest} Con{False{}, Con{True{}, Con{True{}, us}}}:
      As.typed(rest, n, w, lb, Con{True{}, us})
    case Con{C.As.op{C.Op.eqz{}}, rest} Con{True{}, us}:
      As.typed(rest, n, w, lb, Con{False{}, us})
    case Con{C.As.op{C.Op.un{o}}, rest} Con{True{}, us}:
      when(Vd.Wasm.valid.is_unop(Sx.Wasm.Numtype.i64{}, o), As.typed(rest, n, w, lb, Con{True{}, us}))
    case Con{C.As.op{C.Op.bin{o}}, rest} Con{True{}, Con{True{}, us}}:
      when(Vd.Wasm.valid.is_binop(True{}, o), As.typed(rest, n, w, lb, Con{True{}, us}))
    case Con{C.As.op{C.Op.rel{o}}, rest} Con{True{}, Con{True{}, us}}:
      when(Vd.Wasm.valid.is_relop(True{}, o), As.typed(rest, n, w, lb, Con{False{}, us}))
    case Con{C.As.op{C.Op.eqz32{}}, rest} Con{False{}, us}:
      As.typed(rest, n, w, lb, Con{False{}, us})
    case Con{C.As.op{C.Op.bin32{o}}, rest} Con{False{}, Con{False{}, us}}:
      when(Vd.Wasm.valid.is_binop(True{}, o), As.typed(rest, n, w, lb, Con{False{}, us}))
    case Con{C.As.op{C.Op.rel32{o}}, rest} Con{False{}, Con{False{}, us}}:
      when(Vd.Wasm.valid.is_relop(True{}, o), As.typed(rest, n, w, lb, Con{False{}, us}))
    case Con{C.As.op{C.Op.wrap{}}, rest} Con{True{}, us}:
      As.typed(rest, n, w, lb, Con{False{}, us})
    case Con{C.As.op{C.Op.extend{_}}, rest} Con{False{}, us}:
      As.typed(rest, n, w, lb, Con{True{}, us})
    case Con{C.As.i32{_}, rest} us:
      As.typed(rest, n, w, lb, Con{False{}, us})
    case Con{C.As.i64{_, _}, rest} us:
      As.typed(rest, n, w, lb, Con{True{}, us})
    case Con{C.As.ten{_, _}, rest} us:
      As.typed(rest, n, w, lb, Con{True{}, us})
    case Con{C.As.low{_, _}, rest} us:
      As.typed(rest, n, w, lb, Con{True{}, us})
    case Con{C.As.four{_}, rest} us:
      As.typed(rest, n, w, lb, Con{True{}, us})
    case Con{C.As.mask{_}, rest} us:
      As.typed(rest, n, w, lb, Con{True{}, us})
    case Con{C.As.reg{_}, rest} us:
      As.typed(rest, n, w, lb, Con{True{}, us})
    case Con{C.As.reg_set{_}, rest} Con{True{}, us}:
      As.typed(rest, n, w, lb, us)
    case Con{C.As.load{_}, rest} Con{False{}, us}:
      As.typed(rest, n, w, lb, Con{True{}, us})
    case Con{C.As.store{_}, rest} Con{True{}, Con{False{}, us}}:
      As.typed(rest, n, w, lb, us)
    case Con{C.As.load8{}, rest} Con{False{}, us}:
      As.typed(rest, n, w, lb, Con{True{}, us})
    case Con{C.As.store8{}, rest} Con{True{}, Con{False{}, us}}:
      As.typed(rest, n, w, lb, us)
    case Con{C.As.grow{}, rest} Con{False{}, us}:
      As.typed(rest, n, w, lb, Con{False{}, us})
    case Con{C.As.far_load{}, rest} Con{False{}, us}:
      As.typed(rest, n, w, lb, Con{True{}, us})
    case Con{C.As.far_store{}, rest} Con{True{}, Con{False{}, us}}:
      As.typed(rest, n, w, lb, us)
    case Con{C.As.far_grow{}, rest} Con{False{}, us}:
      As.typed(rest, n, w, lb, Con{False{}, us})
    case Con{C.As.get{_}, rest} us:
      As.typed(rest, n, w, lb, Con{w, us})
    case Con{C.As.set{_}, rest} Con{b, us}:
      when(V.same(b, w), As.typed(rest, n, w, lb, us))
    case Con{C.As.tee{_}, rest} Con{b, us}:
      when(V.same(b, w), As.typed(rest, n, w, lb, Con{w, us}))
    case Con{C.As.call{f}, rest} us:
      Call.typed(V.Cn.sig(n, f), us, r => As.typed(rest, n, w, lb, r))
    case Con{C.As.tail{_, f}, Nil{}} us:
      Tail.typed(V.Cn.sig(n, f), w, us)
    case Con{C.As.goto{t}, Nil{}} Con{False{}, us}:
      Tail.typed(V.Cn.type(n, t), w, us)
    case Con{C.As.if{a, b}, rest} Con{False{}, us}:
      when(Ends.one(As.typed(a, n, w, Con{[C.i64()], lb}, Nil{}), True{}), when(Ends.one(As.typed(b, n, w, Con{[C.i64()], lb}, Nil{}), True{}), As.typed(rest, n, w, lb, Con{True{}, us})))
    case Con{C.As.when{a}, rest} Con{False{}, us}:
      when(Ends.none(As.typed(a, n, w, Con{Nil{}, lb}, Nil{})), As.typed(rest, n, w, lb, us))
    case Con{C.As.loop{a}, rest} us:
      when(Ends.one(As.typed(a, n, w, Con{Nil{}, lb}, Nil{}), True{}), As.typed(rest, n, w, lb, Con{True{}, us}))
    case Con{C.As.br{d}, Nil{}} _:
      Br.typed(Vd.Wasm.at(List<&2, Sx.Wasm.Valtype>, lb, d))
    case Con{C.As.flo{o, _}, rest} us:
      Flo.typed(F32.Flo.is_two(o), w, us, r => As.typed(rest, n, w, lb, r))
    case Con{C.As.op{C.Op.return{}}, Nil{}} Con{b, _}:
      when(V.same(b, w), Some{Out.dead{}})
    case Con{C.As.op{C.Op.unreachable{}}, Nil{}} _:
      Some{Out.dead{}}
    case _ _:
      None{}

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

def when.r(ok: Bool, -r: Maybe<&2, Out>, -t: Out, e: {when(ok, r) == Some{t} : Maybe<&2, Out>}) -> {r == Some{t} : Maybe<&2, Out>}:
  match ok:
    case True{}:
      e
    case False{}:
      K.none.some(Out, {r == Some{t} : Maybe<&2, Out>}, t, e)

def when.ok(ok: Bool, -r: Maybe<&2, Out>, -t: Out, e: {when(ok, r) == Some{t} : Maybe<&2, Out>}) -> {ok == True{} : Bool}:
  match ok:
    case True{}:
      {==}
    case False{}:
      K.none.some(Out, {False{} == True{} : Bool}, t, e)

# the first instruction, then the rest
def step(-x: Sx.Wasm.Instr, -xs: List<&2, C.As>, +n: V.Cn, +w: Bool, +lb: Labels(), +vs: List<&2, Bool>, +us: List<&2, Bool>, +k: Nat, +t: Out, -c: List<&2, C.As>,
  hc: {C.As.code(c, Nil{}) == Con{x, C.As.code(xs, Nil{})} : V.Code()},
  h: {V.go(Con{x, C.As.code(xs, Nil{})}, n, w, lb, V.St(w, vs, k)) == V.go(C.As.code(xs, Nil{}), n, w, lb, V.St(w, us, k)) : Maybe<&2, Vd.Wasm.Stack>}, g: Sound(xs, n, w, lb, us, k, t)) -> Sound(c, n, w, lb, vs, k, t):
  %Equal.sym(V.Code(), C.As.code(c, Nil{}), Con{x, C.As.code(xs, Nil{})}, hc) : {V.go(_, n, w, lb, V.St(w, vs, k)) == Some{Out.stack(t, w, k)} : Maybe<&2, Vd.Wasm.Stack>}
  Equal.trans(Maybe<&2, Vd.Wasm.Stack>, V.go(Con{x, C.As.code(xs, Nil{})}, n, w, lb, V.St(w, vs, k)), V.go(C.As.code(xs, Nil{}), n, w, lb, V.St(w, us, k)), Some{Out.stack(t, w, k)}, h, g)

# the last instruction of a code that does not end
def stop(-x: Sx.Wasm.Instr, +n: V.Cn, +w: Bool, +lb: Labels(), +vs: List<&2, Bool>, +k: Nat, +t: Out, -c: List<&2, C.As>, hc: {C.As.code(c, Nil{}) == Con{x, Nil{}} : V.Code()},
  h: {V.go(Con{x, Nil{}}, n, w, lb, V.St(w, vs, k)) == V.go(Nil{}, n, w, lb, V.Dead(w, k)) : Maybe<&2, Vd.Wasm.Stack>}, e: {Some{Out.dead{}} == Some{t} : Maybe<&2, Out>}) -> Sound(c, n, w, lb, vs, k, t):
  %Equal.sym(V.Code(), C.As.code(c, Nil{}), Con{x, Nil{}}, hc) : {V.go(_, n, w, lb, V.St(w, vs, k)) == Some{Out.stack(t, w, k)} : Maybe<&2, Vd.Wasm.Stack>}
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
      step(Sx.Wasm.Instr.call{f}, rest, n, w, lb, vs, Con{v, us}, k, t, Con{C.As.call{f}, rest}, {==}, V.call(n, w, lb, vs, us, k, C.As.code(rest, Nil{}), f, p, v, h, hp), ih(Con{v, us}, e))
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

def tail.pops(m: Maybe<&2, List<&2, Bool>>, +t: Out, e: {Tail.after(m) == Some{t} : Maybe<&2, Out>}) -> K.P2({Some{Out.dead{}} == Some{t} : Maybe<&2, Out>}, {m == Some{K.Maybe.or_else(List<&2, Bool>, m, Nil{})} : Maybe<&2, List<&2, Bool>>}):
  match m:
    case Some{_}:
      (e, {==})
    case None{}:
      K.none.some(Out, K.P2({Some{Out.dead{}} == Some{t} : Maybe<&2, Out>}, {None{} == Some{K.Maybe.or_else(List<&2, Bool>, None{}, Nil{})} : Maybe<&2, List<&2, Bool>>}), t, e)

def tail.of(+y: Bool, +n: V.Cn, +w: Bool, +lb: Labels(), +vs: List<&2, Bool>, +k: Nat, +t: Out, +f: U32, +p: Nat, h: {V.Cn.sig(n, f) == Some{It.Ty{p, w}} : Maybe<&2, It.Ty>},
  r: K.P2({Some{Out.dead{}} == Some{t} : Maybe<&2, Out>}, {V.Pops(p, w, vs) == Some{K.Maybe.or_else(List<&2, Bool>, V.Pops(p, w, vs), Nil{})} : Maybe<&2, List<&2, Bool>>})) -> Sound([C.As.tail{y, f}], n, w, lb, vs, k, t):
  (e, hp) = r
  stop(Sx.Wasm.Instr.return_call{f}, n, w, lb, vs, k, t, [C.As.tail{y, f}], {==}, V.tail(n, w, lb, vs, K.Maybe.or_else(List<&2, Bool>, V.Pops(p, w, vs), Nil{}), k, Nil{}, f, p, h, hp), e)

def tail(s: Maybe<&2, It.Ty>, +y: Bool, +n: V.Cn, +w: Bool, +lb: Labels(), +vs: List<&2, Bool>, +k: Nat, +t: Out, +f: U32, +h: {V.Cn.sig(n, f) == s : Maybe<&2, It.Ty>}, +e: {Tail.typed(s, w, vs) == Some{t} : Maybe<&2, Out>}) ->
  Sound([C.As.tail{y, f}], n, w, lb, vs, k, t):
  match s:
    case Some{It.Ty{+p, +v}}:
      +q = V.same.eq(v, w, when.ok(V.same(v, w), Tail.after(V.Pops(p, v, vs)), t, e))
      tail.of(y, n, w, lb, vs, k, t, f, p, (%q : {V.Cn.sig(n, f) == Some{It.Ty{p, _}} : Maybe<&2, It.Ty>}; h : {V.Cn.sig(n, f) == Some{It.Ty{p, w}} : Maybe<&2, It.Ty>}),
        tail.pops(V.Pops(p, w, vs), t, (%q : {Tail.after(V.Pops(p, _, vs)) == Some{t} : Maybe<&2, Out>}; when.r(V.same(v, w), Tail.after(V.Pops(p, v, vs)), t, e) : {Tail.after(V.Pops(p, w, vs)) == Some{t} : Maybe<&2, Out>})))
    case None{}:
      K.none.some(Out, Sound([C.As.tail{y, f}], n, w, lb, vs, k, t), t, e)

def goto.of(+n: V.Cn, +w: Bool, +lb: Labels(), +vs: List<&2, Bool>, +k: Nat, +t: Out, +y: U32, +p: Nat, h: {V.Cn.type(n, y) == Some{It.Ty{p, w}} : Maybe<&2, It.Ty>},
  r: K.P2({Some{Out.dead{}} == Some{t} : Maybe<&2, Out>}, {V.Pops(p, w, vs) == Some{K.Maybe.or_else(List<&2, Bool>, V.Pops(p, w, vs), Nil{})} : Maybe<&2, List<&2, Bool>>})) -> Sound([C.As.goto{y}], n, w, lb, Con{False{}, vs}, k, t):
  (e, hp) = r
  stop(Sx.Wasm.Instr.return_call_indirect{0, y}, n, w, lb, Con{False{}, vs}, k, t, [C.As.goto{y}], {==}, V.goto(n, w, lb, vs, K.Maybe.or_else(List<&2, Bool>, V.Pops(p, w, vs), Nil{}), k, Nil{}, y, p, h, hp), e)

def goto(s: Maybe<&2, It.Ty>, +n: V.Cn, +w: Bool, +lb: Labels(), +vs: List<&2, Bool>, +k: Nat, +t: Out, +y: U32, +h: {V.Cn.type(n, y) == s : Maybe<&2, It.Ty>}, +e: {Tail.typed(s, w, vs) == Some{t} : Maybe<&2, Out>}) ->
  Sound([C.As.goto{y}], n, w, lb, Con{False{}, vs}, k, t):
  match s:
    case Some{It.Ty{+p, +v}}:
      +q = V.same.eq(v, w, when.ok(V.same(v, w), Tail.after(V.Pops(p, v, vs)), t, e))
      goto.of(n, w, lb, vs, k, t, y, p, (%q : {V.Cn.type(n, y) == Some{It.Ty{p, _}} : Maybe<&2, It.Ty>}; h : {V.Cn.type(n, y) == Some{It.Ty{p, w}} : Maybe<&2, It.Ty>}),
        tail.pops(V.Pops(p, w, vs), t, (%q : {Tail.after(V.Pops(p, _, vs)) == Some{t} : Maybe<&2, Out>}; when.r(V.same(v, w), Tail.after(V.Pops(p, v, vs)), t, e) : {Tail.after(V.Pops(p, w, vs)) == Some{t} : Maybe<&2, Out>})))
    case None{}:
      K.none.some(Out, Sound([C.As.goto{y}], n, w, lb, Con{False{}, vs}, k, t), t, e)

# Operations on floats
# --------------------

def flo(two: Bool, w: Bool, vs: List<&2, Bool>, +o: F32.Flo, +i: U32, +n: V.Cn, +lb: Labels(), +k: Nat, +t: Out, +rest: List<&2, C.As>, h: {F32.Flo.is_two(o) == two : Bool}, hi: V.InLocals(i, k),
  e: {Flo.typed(two, w, vs, r => As.typed(rest, n, w, lb, r)) == Some{t} : Maybe<&2, Out>}, ih: @us: List<&2, Bool> -> @d: {As.typed(rest, n, w, lb, us) == Some{t} : Maybe<&2, Out>} -> Sound(rest, n, w, lb, us, k, t)) ->
  Sound(Con{C.As.flo{o, i}, rest}, n, w, lb, vs, k, t):
  match two w vs:
    case True{} True{} Con{True{}, Con{True{}, +us}}:
      Equal.trans(Maybe<&2, Vd.Wasm.Stack>, V.go(Bl.Is.code(Fo.Flo.code(o), i, C.As.code(rest, Nil{})), n, True{}, lb, V.St(True{}, Con{True{}, Con{True{}, us}}, k)), V.go(C.As.code(rest, Nil{}), n, True{}, lb, V.St(True{}, Con{True{}, us}, k)), Some{Out.stack(t, True{}, k)},
        (%h : {V.go(Bl.Is.code(Fo.Flo.code(o), i, C.As.code(rest, Nil{})), n, True{}, lb, V.St(True{}, Fv.Takes(_, us), k)) == V.go(C.As.code(rest, Nil{}), n, True{}, lb, V.St(True{}, Con{True{}, us}, k)) : Maybe<&2, Vd.Wasm.Stack>};
         Fv.code(o, n, i, lb, k, us, C.As.code(rest, Nil{}), hi)
         : {V.go(Bl.Is.code(Fo.Flo.code(o), i, C.As.code(rest, Nil{})), n, True{}, lb, V.St(True{}, Con{True{}, Con{True{}, us}}, k)) == V.go(C.As.code(rest, Nil{}), n, True{}, lb, V.St(True{}, Con{True{}, us}, k)) : Maybe<&2, Vd.Wasm.Stack>}), ih(Con{True{}, us}, e))
    case False{} True{} Con{True{}, +us}:
      Equal.trans(Maybe<&2, Vd.Wasm.Stack>, V.go(Bl.Is.code(Fo.Flo.code(o), i, C.As.code(rest, Nil{})), n, True{}, lb, V.St(True{}, Con{True{}, us}, k)), V.go(C.As.code(rest, Nil{}), n, True{}, lb, V.St(True{}, Con{True{}, us}, k)), Some{Out.stack(t, True{}, k)},
        (%h : {V.go(Bl.Is.code(Fo.Flo.code(o), i, C.As.code(rest, Nil{})), n, True{}, lb, V.St(True{}, Fv.Takes(_, us), k)) == V.go(C.As.code(rest, Nil{}), n, True{}, lb, V.St(True{}, Con{True{}, us}, k)) : Maybe<&2, Vd.Wasm.Stack>};
         Fv.code(o, n, i, lb, k, us, C.As.code(rest, Nil{}), hi)
         : {V.go(Bl.Is.code(Fo.Flo.code(o), i, C.As.code(rest, Nil{})), n, True{}, lb, V.St(True{}, Con{True{}, us}, k)) == V.go(C.As.code(rest, Nil{}), n, True{}, lb, V.St(True{}, Con{True{}, us}, k)) : Maybe<&2, Vd.Wasm.Stack>}), ih(Con{True{}, us}, e))
    case True{} True{} Nil{}:
      K.none.some(Out, Sound(Con{C.As.flo{o, i}, rest}, n, True{}, lb, Nil{}, k, t), t, e)
    case True{} True{} Con{False{}, +us}:
      K.none.some(Out, Sound(Con{C.As.flo{o, i}, rest}, n, True{}, lb, Con{False{}, us}, k, t), t, e)
    case True{} True{} Con{True{}, Nil{}}:
      K.none.some(Out, Sound(Con{C.As.flo{o, i}, rest}, n, True{}, lb, Con{True{}, Nil{}}, k, t), t, e)
    case True{} True{} Con{True{}, Con{False{}, +us}}:
      K.none.some(Out, Sound(Con{C.As.flo{o, i}, rest}, n, True{}, lb, Con{True{}, Con{False{}, us}}, k, t), t, e)
    case True{} False{} +us:
      K.none.some(Out, Sound(Con{C.As.flo{o, i}, rest}, n, False{}, lb, us, k, t), t, e)
    case False{} True{} Nil{}:
      K.none.some(Out, Sound(Con{C.As.flo{o, i}, rest}, n, True{}, lb, Nil{}, k, t), t, e)
    case False{} True{} Con{False{}, +us}:
      K.none.some(Out, Sound(Con{C.As.flo{o, i}, rest}, n, True{}, lb, Con{False{}, us}, k, t), t, e)
    case False{} False{} +us:
      K.none.some(Out, Sound(Con{C.As.flo{o, i}, rest}, n, False{}, lb, us, k, t), t, e)

# go on from the start of a loop
def br(m: Maybe<&2, List<&2, Sx.Wasm.Valtype>>, +n: V.Cn, +w: Bool, +lb: Labels(), +vs: List<&2, Bool>, +k: Nat, +t: Out, +d: U32, h: {Vd.Wasm.at(List<&2, Sx.Wasm.Valtype>, lb, d) == m : Maybe<&2, List<&2, Sx.Wasm.Valtype>>}, e: {Br.typed(m) == Some{t} : Maybe<&2, Out>}) ->
  Sound([C.As.br{d}], n, w, lb, vs, k, t):
  match m:
    case Some{Nil{}}:
      stop(Sx.Wasm.Instr.br{d}, n, w, lb, vs, k, t, [C.As.br{d}], {==}, V.br(n, w, lb, vs, k, Nil{}, d, h), e)
    case Some{Con{_, _}}:
      K.none.some(Out, Sound([C.As.br{d}], n, w, lb, vs, k, t), t, e)
    case None{}:
      K.none.some(Out, Sound([C.As.br{d}], n, w, lb, vs, k, t), t, e)

# Blocks
# ------

def block.one(r: Maybe<&2, Out>, +a: List<&2, C.As>, +n: V.Cn, +w: Bool, +lb: Labels(), +k: Nat, h: {Ends.one(r, True{}) == True{} : Bool}, e: {As.typed(a, n, w, Con{[C.i64()], lb}, Nil{}) == r : Maybe<&2, Out>},
  ih: @t: Out -> @d: {As.typed(a, n, w, Con{[C.i64()], lb}, Nil{}) == Some{t} : Maybe<&2, Out>} -> Sound(a, n, w, Con{[C.i64()], lb}, Nil{}, k, t)) -> {V.Block(C.As.code(a, Nil{}), n, w, lb, k, [C.i64()]) == True{} : Bool}:
  match r:
    case Some{Out.live{Con{True{}, Nil{}}}}:
      %Equal.sym(Maybe<&2, Vd.Wasm.Stack>, V.go(C.As.code(a, Nil{}), n, w, Con{[C.i64()], lb}, V.St(w, Nil{}, k)), Some{V.St(w, [True{}], k)}, ih(Out.live{[True{}]}, e)) :
        {Vd.Wasm.valid.is_end(V.Cx(n, w, Con{[C.i64()], lb}), _, [C.i64()]) == True{} : Bool}
      {==}
    case Some{Out.dead{}}:
      %Equal.sym(Maybe<&2, Vd.Wasm.Stack>, V.go(C.As.code(a, Nil{}), n, w, Con{[C.i64()], lb}, V.St(w, Nil{}, k)), Some{V.Dead(w, k)}, ih(Out.dead{}, e)) :
        {Vd.Wasm.valid.is_end(V.Cx(n, w, Con{[C.i64()], lb}), _, [C.i64()]) == True{} : Bool}
      {==}
    case Some{Out.live{Nil{}}}:
      K.ff({V.Block(C.As.code(a, Nil{}), n, w, lb, k, [C.i64()]) == True{} : Bool}, h)
    case Some{Out.live{Con{False{}, Nil{}}}}:
      K.ff({V.Block(C.As.code(a, Nil{}), n, w, lb, k, [C.i64()]) == True{} : Bool}, h)
    case Some{Out.live{Con{_, Con{_, _}}}}:
      K.ff({V.Block(C.As.code(a, Nil{}), n, w, lb, k, [C.i64()]) == True{} : Bool}, h)
    case None{}:
      K.ff({V.Block(C.As.code(a, Nil{}), n, w, lb, k, [C.i64()]) == True{} : Bool}, h)

def block.loop(r: Maybe<&2, Out>, +a: List<&2, C.As>, +n: V.Cn, +w: Bool, +lb: Labels(), +k: Nat, h: {Ends.one(r, True{}) == True{} : Bool}, e: {As.typed(a, n, w, Con{Nil{}, lb}, Nil{}) == r : Maybe<&2, Out>},
  ih: @t: Out -> @d: {As.typed(a, n, w, Con{Nil{}, lb}, Nil{}) == Some{t} : Maybe<&2, Out>} -> Sound(a, n, w, Con{Nil{}, lb}, Nil{}, k, t)) -> {V.Round(C.As.code(a, Nil{}), n, w, lb, k) == True{} : Bool}:
  match r:
    case Some{Out.live{Con{True{}, Nil{}}}}:
      %Equal.sym(Maybe<&2, Vd.Wasm.Stack>, V.go(C.As.code(a, Nil{}), n, w, Con{Nil{}, lb}, V.St(w, Nil{}, k)), Some{V.St(w, [True{}], k)}, ih(Out.live{[True{}]}, e)) :
        {Vd.Wasm.valid.is_end(V.Cx(n, w, Con{Nil{}, lb}), _, [C.i64()]) == True{} : Bool}
      {==}
    case Some{Out.dead{}}:
      %Equal.sym(Maybe<&2, Vd.Wasm.Stack>, V.go(C.As.code(a, Nil{}), n, w, Con{Nil{}, lb}, V.St(w, Nil{}, k)), Some{V.Dead(w, k)}, ih(Out.dead{}, e)) :
        {Vd.Wasm.valid.is_end(V.Cx(n, w, Con{Nil{}, lb}), _, [C.i64()]) == True{} : Bool}
      {==}
    case Some{Out.live{Nil{}}}:
      K.ff({V.Round(C.As.code(a, Nil{}), n, w, lb, k) == True{} : Bool}, h)
    case Some{Out.live{Con{False{}, Nil{}}}}:
      K.ff({V.Round(C.As.code(a, Nil{}), n, w, lb, k) == True{} : Bool}, h)
    case Some{Out.live{Con{_, Con{_, _}}}}:
      K.ff({V.Round(C.As.code(a, Nil{}), n, w, lb, k) == True{} : Bool}, h)
    case None{}:
      K.ff({V.Round(C.As.code(a, Nil{}), n, w, lb, k) == True{} : Bool}, h)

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

# a local.set, or a local.tee, of an operand as wide as the locals
def set(b: Bool, +n: V.Cn, w: Bool, +lb: Labels(), +vs: List<&2, Bool>, +k: Nat, +r: V.Code(), +i: U32, +h: V.InLocals(i, k), g: {V.same(b, w) == True{} : Bool}) ->
  {V.go(Con{Sx.Wasm.Instr.local_set{i}, r}, n, w, lb, V.St(w, Con{b, vs}, k)) == V.go(r, n, w, lb, V.St(w, vs, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match b w:
    case True{} True{}:
      V.set(i, n, True{}, lb, vs, k, r, h)
    case False{} False{}:
      V.set(i, n, False{}, lb, vs, k, r, h)
    case True{} False{}:
      K.ff({V.go(Con{Sx.Wasm.Instr.local_set{i}, r}, n, False{}, lb, V.St(False{}, Con{True{}, vs}, k)) == V.go(r, n, False{}, lb, V.St(False{}, vs, k)) : Maybe<&2, Vd.Wasm.Stack>}, g)
    case False{} True{}:
      K.ff({V.go(Con{Sx.Wasm.Instr.local_set{i}, r}, n, True{}, lb, V.St(True{}, Con{False{}, vs}, k)) == V.go(r, n, True{}, lb, V.St(True{}, vs, k)) : Maybe<&2, Vd.Wasm.Stack>}, g)

def tee(b: Bool, +n: V.Cn, w: Bool, +lb: Labels(), +vs: List<&2, Bool>, +k: Nat, +r: V.Code(), +i: U32, +h: V.InLocals(i, k), g: {V.same(b, w) == True{} : Bool}) ->
  {V.go(Con{Sx.Wasm.Instr.local_tee{i}, r}, n, w, lb, V.St(w, Con{b, vs}, k)) == V.go(r, n, w, lb, V.St(w, Con{w, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match b w:
    case True{} True{}:
      V.tee(i, n, True{}, lb, vs, k, r, h)
    case False{} False{}:
      V.tee(i, n, False{}, lb, vs, k, r, h)
    case True{} False{}:
      K.ff({V.go(Con{Sx.Wasm.Instr.local_tee{i}, r}, n, False{}, lb, V.St(False{}, Con{True{}, vs}, k)) == V.go(r, n, False{}, lb, V.St(False{}, Con{False{}, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}, g)
    case False{} True{}:
      K.ff({V.go(Con{Sx.Wasm.Instr.local_tee{i}, r}, n, True{}, lb, V.St(True{}, Con{False{}, vs}, k)) == V.go(r, n, True{}, lb, V.St(True{}, Con{True{}, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}, g)

def ret(b: Bool, +n: V.Cn, w: Bool, +lb: Labels(), +vs: List<&2, Bool>, +k: Nat, g: {V.same(b, w) == True{} : Bool}) ->
  {V.go([C.Op.instr(C.Op.return{})], n, w, lb, V.St(w, Con{b, vs}, k)) == V.go(Nil{}, n, w, lb, V.Dead(w, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match b w:
    case True{} True{}:
      V.ret(n, True{}, lb, vs, k, Nil{})
    case False{} False{}:
      V.ret(n, False{}, lb, vs, k, Nil{})
    case True{} False{}:
      K.ff({V.go([C.Op.instr(C.Op.return{})], n, False{}, lb, V.St(False{}, Con{True{}, vs}, k)) == V.go(Nil{}, n, False{}, lb, V.Dead(False{}, k)) : Maybe<&2, Vd.Wasm.Stack>}, g)
    case False{} True{}:
      K.ff({V.go([C.Op.instr(C.Op.return{})], n, True{}, lb, V.St(True{}, Con{False{}, vs}, k)) == V.go(Nil{}, n, True{}, lb, V.Dead(True{}, k)) : Maybe<&2, Vd.Wasm.Stack>}, g)

# All of it
# ---------

# the validator agrees with the check
def sound(xs: List<&2, C.As>, +n: V.Cn, +w: Bool, +lb: Labels(), vs: List<&2, Bool>, +k: Nat, +t: Out, +hs: {As.seen(xs, n, k) == True{} : Bool}, +e: {As.typed(xs, n, w, lb, vs) == Some{t} : Maybe<&2, Out>}) -> Sound(xs, n, w, lb, vs, k, t):
  match xs vs:
    case Nil{} +us:
      %K.some.inj(Out, Out.live{us}, t, e) : {V.go(Nil{}, n, w, lb, V.St(w, us, k)) == Some{Out.stack(_, w, k)} : Maybe<&2, Vd.Wasm.Stack>}
      {==}
    case Con{C.As.op{C.Op.drop{}}, +rest} Con{+b, +us}:
      step(C.Op.instr(C.Op.drop{}), rest, n, w, lb, Con{b, us}, us, k, t, Con{C.As.op{C.Op.drop{}}, rest}, {==}, V.drop(b, n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, us, k, t, hs, e))
    case Con{C.As.op{C.Op.drop{}}, +rest} Nil{}:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.drop{}}, rest}, n, w, lb, Nil{}, k, t), t, e)
    case Con{C.As.op{C.Op.select{}}, +rest} Con{False{}, Con{True{}, Con{True{}, +us}}}:
      step(C.Op.instr(C.Op.select{}), rest, n, w, lb, Con{False{}, Con{True{}, Con{True{}, us}}}, Con{True{}, us}, k, t, Con{C.As.op{C.Op.select{}}, rest}, {==}, V.select(n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{True{}, us}, k, t, hs, e))
    case Con{C.As.op{C.Op.select{}}, +rest} Nil{}:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.select{}}, rest}, n, w, lb, Nil{}, k, t), t, e)
    case Con{C.As.op{C.Op.select{}}, +rest} Con{True{}, +us}:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.select{}}, rest}, n, w, lb, Con{True{}, us}, k, t), t, e)
    case Con{C.As.op{C.Op.select{}}, +rest} Con{False{}, Nil{}}:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.select{}}, rest}, n, w, lb, Con{False{}, Nil{}}, k, t), t, e)
    case Con{C.As.op{C.Op.select{}}, +rest} Con{False{}, Con{False{}, +us}}:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.select{}}, rest}, n, w, lb, Con{False{}, Con{False{}, us}}, k, t), t, e)
    case Con{C.As.op{C.Op.select{}}, +rest} Con{False{}, Con{True{}, Nil{}}}:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.select{}}, rest}, n, w, lb, Con{False{}, Con{True{}, Nil{}}}, k, t), t, e)
    case Con{C.As.op{C.Op.select{}}, +rest} Con{False{}, Con{True{}, Con{False{}, +us}}}:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.select{}}, rest}, n, w, lb, Con{False{}, Con{True{}, Con{False{}, us}}}, k, t), t, e)
    case Con{C.As.op{C.Op.eqz{}}, +rest} Con{True{}, +us}:
      step(C.Op.instr(C.Op.eqz{}), rest, n, w, lb, Con{True{}, us}, Con{False{}, us}, k, t, Con{C.As.op{C.Op.eqz{}}, rest}, {==}, V.eqz(n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{False{}, us}, k, t, hs, e))
    case Con{C.As.op{C.Op.eqz{}}, +rest} Nil{}:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.eqz{}}, rest}, n, w, lb, Nil{}, k, t), t, e)
    case Con{C.As.op{C.Op.eqz{}}, +rest} Con{False{}, +us}:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.eqz{}}, rest}, n, w, lb, Con{False{}, us}, k, t), t, e)
    case Con{C.As.op{C.Op.un{+o}}, +rest} Con{True{}, +us}:
      step(C.Op.instr(C.Op.un{o}), rest, n, w, lb, Con{True{}, us}, Con{True{}, us}, k, t, Con{C.As.op{C.Op.un{o}}, rest}, {==}, V.un(o, n, w, lb, us, k, C.As.code(rest, Nil{}), when.ok(Vd.Wasm.valid.is_unop(Sx.Wasm.Numtype.i64{}, o), As.typed(rest, n, w, lb, Con{True{}, us}), t, e)), sound(rest, n, w, lb, Con{True{}, us}, k, t, hs, when.r(Vd.Wasm.valid.is_unop(Sx.Wasm.Numtype.i64{}, o), As.typed(rest, n, w, lb, Con{True{}, us}), t, e)))
    case Con{C.As.op{C.Op.un{+o}}, +rest} Nil{}:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.un{o}}, rest}, n, w, lb, Nil{}, k, t), t, e)
    case Con{C.As.op{C.Op.un{+o}}, +rest} Con{False{}, +us}:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.un{o}}, rest}, n, w, lb, Con{False{}, us}, k, t), t, e)
    case Con{C.As.op{C.Op.bin{+o}}, +rest} Con{True{}, Con{True{}, +us}}:
      step(C.Op.instr(C.Op.bin{o}), rest, n, w, lb, Con{True{}, Con{True{}, us}}, Con{True{}, us}, k, t, Con{C.As.op{C.Op.bin{o}}, rest}, {==}, V.bin(o, n, w, lb, us, k, C.As.code(rest, Nil{}), when.ok(Vd.Wasm.valid.is_binop(True{}, o), As.typed(rest, n, w, lb, Con{True{}, us}), t, e)), sound(rest, n, w, lb, Con{True{}, us}, k, t, hs, when.r(Vd.Wasm.valid.is_binop(True{}, o), As.typed(rest, n, w, lb, Con{True{}, us}), t, e)))
    case Con{C.As.op{C.Op.bin{+o}}, +rest} Nil{}:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.bin{o}}, rest}, n, w, lb, Nil{}, k, t), t, e)
    case Con{C.As.op{C.Op.bin{+o}}, +rest} Con{False{}, +us}:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.bin{o}}, rest}, n, w, lb, Con{False{}, us}, k, t), t, e)
    case Con{C.As.op{C.Op.bin{+o}}, +rest} Con{True{}, Nil{}}:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.bin{o}}, rest}, n, w, lb, Con{True{}, Nil{}}, k, t), t, e)
    case Con{C.As.op{C.Op.bin{+o}}, +rest} Con{True{}, Con{False{}, +us}}:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.bin{o}}, rest}, n, w, lb, Con{True{}, Con{False{}, us}}, k, t), t, e)
    case Con{C.As.op{C.Op.rel{+o}}, +rest} Con{True{}, Con{True{}, +us}}:
      step(C.Op.instr(C.Op.rel{o}), rest, n, w, lb, Con{True{}, Con{True{}, us}}, Con{False{}, us}, k, t, Con{C.As.op{C.Op.rel{o}}, rest}, {==}, V.rel(o, n, w, lb, us, k, C.As.code(rest, Nil{}), when.ok(Vd.Wasm.valid.is_relop(True{}, o), As.typed(rest, n, w, lb, Con{False{}, us}), t, e)), sound(rest, n, w, lb, Con{False{}, us}, k, t, hs, when.r(Vd.Wasm.valid.is_relop(True{}, o), As.typed(rest, n, w, lb, Con{False{}, us}), t, e)))
    case Con{C.As.op{C.Op.rel{+o}}, +rest} Nil{}:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.rel{o}}, rest}, n, w, lb, Nil{}, k, t), t, e)
    case Con{C.As.op{C.Op.rel{+o}}, +rest} Con{False{}, +us}:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.rel{o}}, rest}, n, w, lb, Con{False{}, us}, k, t), t, e)
    case Con{C.As.op{C.Op.rel{+o}}, +rest} Con{True{}, Nil{}}:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.rel{o}}, rest}, n, w, lb, Con{True{}, Nil{}}, k, t), t, e)
    case Con{C.As.op{C.Op.rel{+o}}, +rest} Con{True{}, Con{False{}, +us}}:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.rel{o}}, rest}, n, w, lb, Con{True{}, Con{False{}, us}}, k, t), t, e)
    case Con{C.As.op{C.Op.eqz32{}}, +rest} Con{False{}, +us}:
      step(C.Op.instr(C.Op.eqz32{}), rest, n, w, lb, Con{False{}, us}, Con{False{}, us}, k, t, Con{C.As.op{C.Op.eqz32{}}, rest}, {==}, V.eqz32(n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{False{}, us}, k, t, hs, e))
    case Con{C.As.op{C.Op.eqz32{}}, +rest} Nil{}:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.eqz32{}}, rest}, n, w, lb, Nil{}, k, t), t, e)
    case Con{C.As.op{C.Op.eqz32{}}, +rest} Con{True{}, +us}:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.eqz32{}}, rest}, n, w, lb, Con{True{}, us}, k, t), t, e)
    case Con{C.As.op{C.Op.bin32{+o}}, +rest} Con{False{}, Con{False{}, +us}}:
      step(C.Op.instr(C.Op.bin32{o}), rest, n, w, lb, Con{False{}, Con{False{}, us}}, Con{False{}, us}, k, t, Con{C.As.op{C.Op.bin32{o}}, rest}, {==}, V.bin32(o, n, w, lb, us, k, C.As.code(rest, Nil{}), when.ok(Vd.Wasm.valid.is_binop(True{}, o), As.typed(rest, n, w, lb, Con{False{}, us}), t, e)), sound(rest, n, w, lb, Con{False{}, us}, k, t, hs, when.r(Vd.Wasm.valid.is_binop(True{}, o), As.typed(rest, n, w, lb, Con{False{}, us}), t, e)))
    case Con{C.As.op{C.Op.bin32{+o}}, +rest} Nil{}:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.bin32{o}}, rest}, n, w, lb, Nil{}, k, t), t, e)
    case Con{C.As.op{C.Op.bin32{+o}}, +rest} Con{True{}, +us}:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.bin32{o}}, rest}, n, w, lb, Con{True{}, us}, k, t), t, e)
    case Con{C.As.op{C.Op.bin32{+o}}, +rest} Con{False{}, Nil{}}:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.bin32{o}}, rest}, n, w, lb, Con{False{}, Nil{}}, k, t), t, e)
    case Con{C.As.op{C.Op.bin32{+o}}, +rest} Con{False{}, Con{True{}, +us}}:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.bin32{o}}, rest}, n, w, lb, Con{False{}, Con{True{}, us}}, k, t), t, e)
    case Con{C.As.op{C.Op.rel32{+o}}, +rest} Con{False{}, Con{False{}, +us}}:
      step(C.Op.instr(C.Op.rel32{o}), rest, n, w, lb, Con{False{}, Con{False{}, us}}, Con{False{}, us}, k, t, Con{C.As.op{C.Op.rel32{o}}, rest}, {==}, V.rel32(o, n, w, lb, us, k, C.As.code(rest, Nil{}), when.ok(Vd.Wasm.valid.is_relop(True{}, o), As.typed(rest, n, w, lb, Con{False{}, us}), t, e)), sound(rest, n, w, lb, Con{False{}, us}, k, t, hs, when.r(Vd.Wasm.valid.is_relop(True{}, o), As.typed(rest, n, w, lb, Con{False{}, us}), t, e)))
    case Con{C.As.op{C.Op.rel32{+o}}, +rest} Nil{}:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.rel32{o}}, rest}, n, w, lb, Nil{}, k, t), t, e)
    case Con{C.As.op{C.Op.rel32{+o}}, +rest} Con{True{}, +us}:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.rel32{o}}, rest}, n, w, lb, Con{True{}, us}, k, t), t, e)
    case Con{C.As.op{C.Op.rel32{+o}}, +rest} Con{False{}, Nil{}}:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.rel32{o}}, rest}, n, w, lb, Con{False{}, Nil{}}, k, t), t, e)
    case Con{C.As.op{C.Op.rel32{+o}}, +rest} Con{False{}, Con{True{}, +us}}:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.rel32{o}}, rest}, n, w, lb, Con{False{}, Con{True{}, us}}, k, t), t, e)
    case Con{C.As.op{C.Op.wrap{}}, +rest} Con{True{}, +us}:
      step(C.Op.instr(C.Op.wrap{}), rest, n, w, lb, Con{True{}, us}, Con{False{}, us}, k, t, Con{C.As.op{C.Op.wrap{}}, rest}, {==}, V.wrap(n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{False{}, us}, k, t, hs, e))
    case Con{C.As.op{C.Op.wrap{}}, +rest} Nil{}:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.wrap{}}, rest}, n, w, lb, Nil{}, k, t), t, e)
    case Con{C.As.op{C.Op.wrap{}}, +rest} Con{False{}, +us}:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.wrap{}}, rest}, n, w, lb, Con{False{}, us}, k, t), t, e)
    case Con{C.As.op{C.Op.extend{+s}}, +rest} Con{False{}, +us}:
      step(C.Op.instr(C.Op.extend{s}), rest, n, w, lb, Con{False{}, us}, Con{True{}, us}, k, t, Con{C.As.op{C.Op.extend{s}}, rest}, {==}, V.extend(s, n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{True{}, us}, k, t, hs, e))
    case Con{C.As.op{C.Op.extend{+s}}, +rest} Nil{}:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.extend{s}}, rest}, n, w, lb, Nil{}, k, t), t, e)
    case Con{C.As.op{C.Op.extend{+s}}, +rest} Con{True{}, +us}:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.extend{s}}, rest}, n, w, lb, Con{True{}, us}, k, t), t, e)
    case Con{C.As.i32{+x}, +rest} +us:
      step(Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{x}}, rest, n, w, lb, us, Con{False{}, us}, k, t, Con{C.As.i32{x}, rest}, {==}, V.const32(x, n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{False{}, us}, k, t, hs, e))
    case Con{C.As.i64{+hi, +lo}, +rest} +us:
      step(Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(hi, lo)}}, rest, n, w, lb, us, Con{True{}, us}, k, t, Con{C.As.i64{hi, lo}, rest}, {==}, V.const64(H.W64(hi, lo), n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{True{}, us}, k, t, hs, e))
    case Con{C.As.ten{+hi, +lo}, +rest} +us:
      step(Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(hi, lo)}}, rest, n, w, lb, us, Con{True{}, us}, k, t, Con{C.As.ten{hi, lo}, rest}, {==}, V.const64(H.W64(hi, lo), n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{True{}, us}, k, t, hs, e))
    case Con{C.As.low{+hi, +lo}, +rest} +us:
      step(Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(hi, lo)}}, rest, n, w, lb, us, Con{True{}, us}, k, t, Con{C.As.low{hi, lo}, rest}, {==}, V.const64(H.W64(hi, lo), n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{True{}, us}, k, t, hs, e))
    case Con{C.As.four{+x}, +rest} +us:
      step(Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(0, x)}}, rest, n, w, lb, us, Con{True{}, us}, k, t, Con{C.As.four{x}, rest}, {==}, V.const64(H.W64(0, x), n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{True{}, us}, k, t, hs, e))
    case Con{C.As.mask{+m}, +rest} +us:
      step(Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{C.Mask.word(m)}}, rest, n, w, lb, us, Con{True{}, us}, k, t, Con{C.As.mask{m}, rest}, {==}, V.const64(C.Mask.word(m), n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{True{}, us}, k, t, hs, e))
    case Con{C.As.reg{+i}, +rest} +us:
      step(Sx.Wasm.Instr.global_get{i}, rest, n, w, lb, us, Con{True{}, us}, k, t, Con{C.As.reg{i}, rest}, {==}, V.reg(i, n, w, lb, us, k, C.As.code(rest, Nil{}), reg.in(n, i, K.and.l(Reg.seen(i, n), As.seen(rest, n, k), hs))), sound(rest, n, w, lb, Con{True{}, us}, k, t, K.and.r(Reg.seen(i, n), As.seen(rest, n, k), hs), e))
    case Con{C.As.reg_set{+i}, +rest} Con{True{}, +us}:
      step(Sx.Wasm.Instr.global_set{i}, rest, n, w, lb, Con{True{}, us}, us, k, t, Con{C.As.reg_set{i}, rest}, {==}, V.reg_set(i, n, w, lb, us, k, C.As.code(rest, Nil{}), reg.in(n, i, K.and.l(Reg.seen(i, n), As.seen(rest, n, k), hs))), sound(rest, n, w, lb, us, k, t, K.and.r(Reg.seen(i, n), As.seen(rest, n, k), hs), e))
    case Con{C.As.reg_set{+i}, +rest} Nil{}:
      K.none.some(Out, Sound(Con{C.As.reg_set{i}, rest}, n, w, lb, Nil{}, k, t), t, e)
    case Con{C.As.reg_set{+i}, +rest} Con{False{}, +us}:
      K.none.some(Out, Sound(Con{C.As.reg_set{i}, rest}, n, w, lb, Con{False{}, us}, k, t), t, e)
    case Con{C.As.load{+o}, +rest} Con{False{}, +us}:
      step(Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(o)}, rest, n, w, lb, Con{False{}, us}, Con{True{}, us}, k, t, Con{C.As.load{o}, rest}, {==}, V.load(o, n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{True{}, us}, k, t, hs, e))
    case Con{C.As.load{+o}, +rest} Nil{}:
      K.none.some(Out, Sound(Con{C.As.load{o}, rest}, n, w, lb, Nil{}, k, t), t, e)
    case Con{C.As.load{+o}, +rest} Con{True{}, +us}:
      K.none.some(Out, Sound(Con{C.As.load{o}, rest}, n, w, lb, Con{True{}, us}, k, t), t, e)
    case Con{C.As.store{+o}, +rest} Con{True{}, Con{False{}, +us}}:
      step(Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(o)}, rest, n, w, lb, Con{True{}, Con{False{}, us}}, us, k, t, Con{C.As.store{o}, rest}, {==}, V.store(o, n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, us, k, t, hs, e))
    case Con{C.As.store{+o}, +rest} Nil{}:
      K.none.some(Out, Sound(Con{C.As.store{o}, rest}, n, w, lb, Nil{}, k, t), t, e)
    case Con{C.As.store{+o}, +rest} Con{False{}, +us}:
      K.none.some(Out, Sound(Con{C.As.store{o}, rest}, n, w, lb, Con{False{}, us}, k, t), t, e)
    case Con{C.As.store{+o}, +rest} Con{True{}, Nil{}}:
      K.none.some(Out, Sound(Con{C.As.store{o}, rest}, n, w, lb, Con{True{}, Nil{}}, k, t), t, e)
    case Con{C.As.store{+o}, +rest} Con{True{}, Con{True{}, +us}}:
      K.none.some(Out, Sound(Con{C.As.store{o}, rest}, n, w, lb, Con{True{}, Con{True{}, us}}, k, t), t, e)
    case Con{C.As.load8{}, +rest} Con{False{}, +us}:
      step(Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{8n, False{}}}, C.arg1()}, rest, n, w, lb, Con{False{}, us}, Con{True{}, us}, k, t, Con{C.As.load8{}, rest}, {==}, V.load8(n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{True{}, us}, k, t, hs, e))
    case Con{C.As.load8{}, +rest} Nil{}:
      K.none.some(Out, Sound(Con{C.As.load8{}, rest}, n, w, lb, Nil{}, k, t), t, e)
    case Con{C.As.load8{}, +rest} Con{True{}, +us}:
      K.none.some(Out, Sound(Con{C.As.load8{}, rest}, n, w, lb, Con{True{}, us}, k, t), t, e)
    case Con{C.As.store8{}, +rest} Con{True{}, Con{False{}, +us}}:
      step(Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{8n}, C.arg1()}, rest, n, w, lb, Con{True{}, Con{False{}, us}}, us, k, t, Con{C.As.store8{}, rest}, {==}, V.store8(n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, us, k, t, hs, e))
    case Con{C.As.store8{}, +rest} Nil{}:
      K.none.some(Out, Sound(Con{C.As.store8{}, rest}, n, w, lb, Nil{}, k, t), t, e)
    case Con{C.As.store8{}, +rest} Con{False{}, +us}:
      K.none.some(Out, Sound(Con{C.As.store8{}, rest}, n, w, lb, Con{False{}, us}, k, t), t, e)
    case Con{C.As.store8{}, +rest} Con{True{}, Nil{}}:
      K.none.some(Out, Sound(Con{C.As.store8{}, rest}, n, w, lb, Con{True{}, Nil{}}, k, t), t, e)
    case Con{C.As.store8{}, +rest} Con{True{}, Con{True{}, +us}}:
      K.none.some(Out, Sound(Con{C.As.store8{}, rest}, n, w, lb, Con{True{}, Con{True{}, us}}, k, t), t, e)
    case Con{C.As.grow{}, +rest} Con{False{}, +us}:
      step(Sx.Wasm.Instr.memory_grow{0}, rest, n, w, lb, Con{False{}, us}, Con{False{}, us}, k, t, Con{C.As.grow{}, rest}, {==}, V.grow(n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{False{}, us}, k, t, hs, e))
    case Con{C.As.grow{}, +rest} Nil{}:
      K.none.some(Out, Sound(Con{C.As.grow{}, rest}, n, w, lb, Nil{}, k, t), t, e)
    case Con{C.As.grow{}, +rest} Con{True{}, +us}:
      K.none.some(Out, Sound(Con{C.As.grow{}, rest}, n, w, lb, Con{True{}, us}, k, t), t, e)
    case Con{C.As.far_load{}, +rest} Con{False{}, +us}:
      step(Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, rest, n, w, lb, Con{False{}, us}, Con{True{}, us}, k, t, Con{C.As.far_load{}, rest}, {==}, V.far_load(n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{True{}, us}, k, t, hs, e))
    case Con{C.As.far_load{}, +rest} Nil{}:
      K.none.some(Out, Sound(Con{C.As.far_load{}, rest}, n, w, lb, Nil{}, k, t), t, e)
    case Con{C.As.far_load{}, +rest} Con{True{}, +us}:
      K.none.some(Out, Sound(Con{C.As.far_load{}, rest}, n, w, lb, Con{True{}, us}, k, t), t, e)
    case Con{C.As.far_store{}, +rest} Con{True{}, Con{False{}, +us}}:
      step(Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, rest, n, w, lb, Con{True{}, Con{False{}, us}}, us, k, t, Con{C.As.far_store{}, rest}, {==}, V.far_store(n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, us, k, t, hs, e))
    case Con{C.As.far_store{}, +rest} Nil{}:
      K.none.some(Out, Sound(Con{C.As.far_store{}, rest}, n, w, lb, Nil{}, k, t), t, e)
    case Con{C.As.far_store{}, +rest} Con{False{}, +us}:
      K.none.some(Out, Sound(Con{C.As.far_store{}, rest}, n, w, lb, Con{False{}, us}, k, t), t, e)
    case Con{C.As.far_store{}, +rest} Con{True{}, Nil{}}:
      K.none.some(Out, Sound(Con{C.As.far_store{}, rest}, n, w, lb, Con{True{}, Nil{}}, k, t), t, e)
    case Con{C.As.far_store{}, +rest} Con{True{}, Con{True{}, +us}}:
      K.none.some(Out, Sound(Con{C.As.far_store{}, rest}, n, w, lb, Con{True{}, Con{True{}, us}}, k, t), t, e)
    case Con{C.As.far_grow{}, +rest} Con{False{}, +us}:
      step(Sx.Wasm.Instr.memory_grow{1}, rest, n, w, lb, Con{False{}, us}, Con{False{}, us}, k, t, Con{C.As.far_grow{}, rest}, {==}, V.far_grow(n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{False{}, us}, k, t, hs, e))
    case Con{C.As.far_grow{}, +rest} Nil{}:
      K.none.some(Out, Sound(Con{C.As.far_grow{}, rest}, n, w, lb, Nil{}, k, t), t, e)
    case Con{C.As.far_grow{}, +rest} Con{True{}, +us}:
      K.none.some(Out, Sound(Con{C.As.far_grow{}, rest}, n, w, lb, Con{True{}, us}, k, t), t, e)
    case Con{C.As.set{+i}, +rest} Con{+b, +us}:
      step(Sx.Wasm.Instr.local_set{i}, rest, n, w, lb, Con{b, us}, us, k, t, Con{C.As.set{i}, rest}, {==}, set(b, n, w, lb, us, k, C.As.code(rest, Nil{}), i, K.and.l(Nat.is_lt(U32.to_nat(i), k), As.seen(rest, n, k), hs), when.ok(V.same(b, w), As.typed(rest, n, w, lb, us), t, e)),
        sound(rest, n, w, lb, us, k, t, K.and.r(Nat.is_lt(U32.to_nat(i), k), As.seen(rest, n, k), hs), when.r(V.same(b, w), As.typed(rest, n, w, lb, us), t, e)))
    case Con{C.As.set{+i}, +rest} Nil{}:
      K.none.some(Out, Sound(Con{C.As.set{i}, rest}, n, w, lb, Nil{}, k, t), t, e)
    case Con{C.As.tee{+i}, +rest} Con{+b, +us}:
      step(Sx.Wasm.Instr.local_tee{i}, rest, n, w, lb, Con{b, us}, Con{w, us}, k, t, Con{C.As.tee{i}, rest}, {==}, tee(b, n, w, lb, us, k, C.As.code(rest, Nil{}), i, K.and.l(Nat.is_lt(U32.to_nat(i), k), As.seen(rest, n, k), hs), when.ok(V.same(b, w), As.typed(rest, n, w, lb, Con{w, us}), t, e)),
        sound(rest, n, w, lb, Con{w, us}, k, t, K.and.r(Nat.is_lt(U32.to_nat(i), k), As.seen(rest, n, k), hs), when.r(V.same(b, w), As.typed(rest, n, w, lb, Con{w, us}), t, e)))
    case Con{C.As.tee{+i}, +rest} Nil{}:
      K.none.some(Out, Sound(Con{C.As.tee{i}, rest}, n, w, lb, Nil{}, k, t), t, e)
    case Con{C.As.get{+i}, +rest} +us:
      step(Sx.Wasm.Instr.local_get{i}, rest, n, w, lb, us, Con{w, us}, k, t, Con{C.As.get{i}, rest}, {==}, V.get(i, n, w, lb, us, k, C.As.code(rest, Nil{}), K.and.l(Nat.is_lt(U32.to_nat(i), k), As.seen(rest, n, k), hs)),
        sound(rest, n, w, lb, Con{w, us}, k, t, K.and.r(Nat.is_lt(U32.to_nat(i), k), As.seen(rest, n, k), hs), e))
    case Con{C.As.call{+f}, +rest} +us:
      call(V.Cn.sig(n, f), n, w, lb, us, k, t, f, rest, {==}, e, r => d => sound(rest, n, w, lb, r, k, t, hs, d))
    case Con{C.As.tail{+y, +f}, Nil{}} +us:
      tail(V.Cn.sig(n, f), y, n, w, lb, us, k, t, f, {==}, e)
    case Con{C.As.tail{+y, +f}, Con{+x, +rest}} +us:
      K.none.some(Out, Sound(Con{C.As.tail{y, f}, Con{x, rest}}, n, w, lb, us, k, t), t, e)
    case Con{C.As.goto{+y}, Nil{}} Con{False{}, +us}:
      goto(V.Cn.type(n, y), n, w, lb, us, k, t, y, {==}, e)
    case Con{C.As.goto{+y}, Nil{}} Nil{}:
      K.none.some(Out, Sound([C.As.goto{y}], n, w, lb, Nil{}, k, t), t, e)
    case Con{C.As.goto{+y}, Nil{}} Con{True{}, +us}:
      K.none.some(Out, Sound([C.As.goto{y}], n, w, lb, Con{True{}, us}, k, t), t, e)
    case Con{C.As.goto{+y}, Con{+x, +rest}} +us:
      K.none.some(Out, Sound(Con{C.As.goto{y}, Con{x, rest}}, n, w, lb, us, k, t), t, e)
    case Con{C.As.op{C.Op.return{}}, Nil{}} Con{+b, +us}:
      stop(C.Op.instr(C.Op.return{}), n, w, lb, Con{b, us}, k, t, [C.As.op{C.Op.return{}}], {==}, ret(b, n, w, lb, us, k, when.ok(V.same(b, w), Some{Out.dead{}}, t, e)), when.r(V.same(b, w), Some{Out.dead{}}, t, e))
    case Con{C.As.op{C.Op.return{}}, Nil{}} Nil{}:
      K.none.some(Out, Sound([C.As.op{C.Op.return{}}], n, w, lb, Nil{}, k, t), t, e)
    case Con{C.As.op{C.Op.return{}}, Con{+x, +rest}} +us:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.return{}}, Con{x, rest}}, n, w, lb, us, k, t), t, e)
    case Con{C.As.op{C.Op.unreachable{}}, Nil{}} +us:
      stop(C.Op.instr(C.Op.unreachable{}), n, w, lb, us, k, t, [C.As.op{C.Op.unreachable{}}], {==}, V.unreachable(n, w, lb, us, k, Nil{}), e)
    case Con{C.As.op{C.Op.unreachable{}}, Con{+x, +rest}} +us:
      K.none.some(Out, Sound(Con{C.As.op{C.Op.unreachable{}}, Con{x, rest}}, n, w, lb, us, k, t), t, e)
    case Con{C.As.if{+a, +b}, +rest} Con{False{}, +us}:
      +oa = Ends.one(As.typed(a, n, w, Con{[C.i64()], lb}, Nil{}), True{})
      +ob = Ends.one(As.typed(b, n, w, Con{[C.i64()], lb}, Nil{}), True{})
      +tr = As.typed(rest, n, w, lb, Con{True{}, us})
      +e2 = when.r(oa, when(ob, tr), t, e)
      +h2 = K.and.r(As.seen(a, n, k), Bool.and(As.seen(b, n, k), As.seen(rest, n, k)), hs)
      step(Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.value{C.i64()}, C.As.code(a, Nil{}), C.As.code(b, Nil{})}, rest, n, w, lb, Con{False{}, us}, Con{True{}, us}, k, t, Con{C.As.if{a, b}, rest}, {==},
        V.if(n, w, lb, us, k, C.As.code(rest, Nil{}), C.As.code(a, Nil{}), C.As.code(b, Nil{}),
          block.one(As.typed(a, n, w, Con{[C.i64()], lb}, Nil{}), a, n, w, lb, k, when.ok(oa, when(ob, tr), t, e), {==}, u => d => sound(a, n, w, Con{[C.i64()], lb}, Nil{}, k, u, K.and.l(As.seen(a, n, k), Bool.and(As.seen(b, n, k), As.seen(rest, n, k)), hs), d)),
          block.one(As.typed(b, n, w, Con{[C.i64()], lb}, Nil{}), b, n, w, lb, k, when.ok(ob, tr, t, e2), {==}, u => d => sound(b, n, w, Con{[C.i64()], lb}, Nil{}, k, u, K.and.l(As.seen(b, n, k), As.seen(rest, n, k), h2), d))),
        sound(rest, n, w, lb, Con{True{}, us}, k, t, K.and.r(As.seen(b, n, k), As.seen(rest, n, k), h2), when.r(ob, tr, t, e2)))
    case Con{C.As.if{+a, +b}, +rest} Nil{}:
      K.none.some(Out, Sound(Con{C.As.if{a, b}, rest}, n, w, lb, Nil{}, k, t), t, e)
    case Con{C.As.if{+a, +b}, +rest} Con{True{}, +us}:
      K.none.some(Out, Sound(Con{C.As.if{a, b}, rest}, n, w, lb, Con{True{}, us}, k, t), t, e)
    case Con{C.As.when{+a}, +rest} Con{False{}, +us}:
      +oa = Ends.none(As.typed(a, n, w, Con{Nil{}, lb}, Nil{}))
      +tr = As.typed(rest, n, w, lb, us)
      step(Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, C.As.code(a, Nil{}), Nil{}}, rest, n, w, lb, Con{False{}, us}, us, k, t, Con{C.As.when{a}, rest}, {==},
        V.when(n, w, lb, us, k, C.As.code(rest, Nil{}), C.As.code(a, Nil{}),
          block.none(As.typed(a, n, w, Con{Nil{}, lb}, Nil{}), a, n, w, lb, k, when.ok(oa, tr, t, e), {==}, u => d => sound(a, n, w, Con{Nil{}, lb}, Nil{}, k, u, K.and.l(As.seen(a, n, k), As.seen(rest, n, k), hs), d))),
        sound(rest, n, w, lb, us, k, t, K.and.r(As.seen(a, n, k), As.seen(rest, n, k), hs), when.r(oa, tr, t, e)))
    case Con{C.As.when{+a}, +rest} Nil{}:
      K.none.some(Out, Sound(Con{C.As.when{a}, rest}, n, w, lb, Nil{}, k, t), t, e)
    case Con{C.As.when{+a}, +rest} Con{True{}, +us}:
      K.none.some(Out, Sound(Con{C.As.when{a}, rest}, n, w, lb, Con{True{}, us}, k, t), t, e)
    case Con{C.As.loop{+a}, +rest} +us:
      +oa = Ends.one(As.typed(a, n, w, Con{Nil{}, lb}, Nil{}), True{})
      +tr = As.typed(rest, n, w, lb, Con{True{}, us})
      step(Sx.Wasm.Instr.loop{Sx.Wasm.Blocktype.value{C.i64()}, C.As.code(a, Nil{})}, rest, n, w, lb, us, Con{True{}, us}, k, t, Con{C.As.loop{a}, rest}, {==},
        V.loop(n, w, lb, us, k, C.As.code(rest, Nil{}), C.As.code(a, Nil{}),
          block.loop(As.typed(a, n, w, Con{Nil{}, lb}, Nil{}), a, n, w, lb, k, when.ok(oa, tr, t, e), {==}, u => d => sound(a, n, w, Con{Nil{}, lb}, Nil{}, k, u, K.and.l(As.seen(a, n, k), As.seen(rest, n, k), hs), d))),
        sound(rest, n, w, lb, Con{True{}, us}, k, t, K.and.r(As.seen(a, n, k), As.seen(rest, n, k), hs), when.r(oa, tr, t, e)))
    case Con{C.As.flo{+o, +i}, +rest} +us:
      flo(F32.Flo.is_two(o), w, us, o, i, n, lb, k, t, rest, {==}, K.and.l(Nat.is_lt(U32.to_nat(i), k), As.seen(rest, n, k), hs), e, r => d => sound(rest, n, w, lb, r, k, t, K.and.r(Nat.is_lt(U32.to_nat(i), k), As.seen(rest, n, k), hs), d))
    case Con{C.As.br{+d}, Nil{}} +us:
      br(Vd.Wasm.at(List<&2, Sx.Wasm.Valtype>, lb, d), n, w, lb, us, k, t, d, {==}, e)
    case Con{C.As.br{+d}, Con{+x, +rest}} +us:
      K.none.some(Out, Sound(Con{C.As.br{d}, Con{x, rest}}, n, w, lb, us, k, t), t, e)
