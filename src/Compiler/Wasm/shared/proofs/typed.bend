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
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/shared.bend as Sd
import ./terms.bend as Te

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
      Sd.Bool.is_eq(b, w)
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
      us

def Call.typed(t: Maybe<&2, It.Ty>, vs: List<&2, Bool>, more: List<&2, Bool> -> Maybe<&2, Out>) -> Maybe<&2, Out>:
  match t:
    case Some{It.Ty{p, +v}}:
      Call.after(V.Pops(p, v, vs), v, more)
    case None{}:
      t

# a tail call of a function of the type t, in one of the width w
def Tail.after(us: Maybe<&2, List<&2, Bool>>) -> Maybe<&2, Out>:
  match us:
    case Some{_}:
      Some{Out.dead{}}
    case None{}:
      us

def Tail.typed(t: Maybe<&2, It.Ty>, w: Bool, vs: List<&2, Bool>) -> Maybe<&2, Out>:
  match t:
    case Some{It.Ty{p, +v}}:
      when(Sd.Bool.is_eq(v, w), Tail.after(V.Pops(p, v, vs)))
    case None{}:
      t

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
      more(Con{two, us})
    case False{} True{} Con{True{}, us}:
      more(Con{w, us})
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
    case Con{C.As.op{C.Op.un{o}}, rest} Con{True{}, _}:
      when(Vd.Wasm.valid.is_unop(Sx.Wasm.Numtype.i64{}, o), As.typed(rest, n, w, lb, vs))
    case Con{C.As.op{C.Op.bin{o}}, rest} Con{True{}, Con{True{}, us}}:
      when(Vd.Wasm.valid.is_binop(True{}, o), As.typed(rest, n, w, lb, Con{True{}, us}))
    case Con{C.As.op{C.Op.rel{o}}, rest} Con{True{}, Con{True{}, us}}:
      when(Vd.Wasm.valid.is_relop(True{}, o), As.typed(rest, n, w, lb, Con{False{}, us}))
    case Con{C.As.op{C.Op.eqz32{}}, rest} Con{False{}, _}:
      As.typed(rest, n, w, lb, vs)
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
    case Con{C.As.grow{}, rest} Con{False{}, _}:
      As.typed(rest, n, w, lb, vs)
    case Con{C.As.far_load{}, rest} Con{False{}, us}:
      As.typed(rest, n, w, lb, Con{True{}, us})
    case Con{C.As.far_store{}, rest} Con{True{}, Con{False{}, us}}:
      As.typed(rest, n, w, lb, us)
    case Con{C.As.far_grow{}, rest} Con{False{}, _}:
      As.typed(rest, n, w, lb, vs)
    case Con{C.As.get{_}, rest} us:
      As.typed(rest, n, w, lb, Con{w, us})
    case Con{C.As.set{_}, rest} Con{b, us}:
      when(Sd.Bool.is_eq(b, w), As.typed(rest, n, w, lb, us))
    case Con{C.As.tee{_}, rest} Con{b, us}:
      when(Sd.Bool.is_eq(b, w), As.typed(rest, n, w, lb, Con{w, us}))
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
      when(Sd.Bool.is_eq(b, w), Some{Out.dead{}})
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

def some.Sound(-xs: List<&2, C.As>, -n: V.Cn, -w: Bool, -lb: Labels(), -vs: List<&2, Bool>, -k: Nat, -t: Out, e: {None{} == Some{t} : Maybe<&2, (Out)>}) ->  Sound(xs, n, w, lb, vs, k, t):
  K.none.some(Out, Sound(xs, n, w, lb, vs, k, t), t, e)


def when.r(ok: Bool, -r: Maybe<&2, Out>, -t: Out, e: {when(ok, r) == Some{t} : Maybe<&2, Out>}) -> {r == Some{t} : Maybe<&2, Out>}:
  match ok:
    case True{}:
      e
    case False{}:
      K.none.some(Out, {r == Some{t} : Maybe<&2, Out>}, t, e)

def when.ok(ok: Bool, -r: Maybe<&2, Out>, -t: Out, e: {when(ok, r) == Some{t} : Maybe<&2, Out>}) -> K.Yes(ok):
  match ok:
    case True{}:
      {==}
    case False{}:
      K.none.some(Out, K.Yes(ok), t, e)

# the first instruction, then the rest
def step(-x: Sx.Wasm.Instr, -xs: List<&2, C.As>, +n: V.Cn, +w: Bool, +lb: Labels(), +vs: List<&2, Bool>, +us: List<&2, Bool>, +k: Nat, +t: Out, -c: List<&2, C.As>,
  hc: {C.As.code(c, Nil{}) == Con{x, C.As.code(xs, Nil{})} : V.Code()},
  h: {V.go(Con{x, C.As.code(xs, Nil{})}, n, w, lb, V.St(w, vs, k)) == V.go(C.As.code(xs, Nil{}), n, w, lb, V.St(w, us, k)) : Maybe<&2, Vd.Wasm.Stack>}, g: Sound(xs, n, w, lb, us, k, t)) -> Sound(c, n, w, lb, vs, k, t):
  %Equal.sym(V.Code(), C.As.code(c, Nil{}), Con{x, C.As.code(xs, Nil{})}, hc) : {V.go(_, n, w, lb, V.St(w, vs, k)) == Some{Out.stack(t, w, k)} : Maybe<&2, Vd.Wasm.Stack>}
  %g : {V.go(Con{x, C.As.code(xs, Nil{})}, n, w, lb, V.St(w, vs, k)) == _ : Maybe<&2, Vd.Wasm.Stack>}
  h

# the last instruction of a code that does not end
def stop(-x: Sx.Wasm.Instr, +n: V.Cn, +w: Bool, +lb: Labels(), +vs: List<&2, Bool>, +k: Nat, +t: Out, -c: List<&2, C.As>, hc: {C.As.code(c, Nil{}) == Con{x, Nil{}} : V.Code()},
  h: {V.go(Con{x, Nil{}}, n, w, lb, V.St(w, vs, k)) == V.go(Nil{}, n, w, lb, V.Dead(w, k)) : Maybe<&2, Vd.Wasm.Stack>}, e: {Some{Out.dead{}} == Some{t} : Maybe<&2, Out>}) -> Sound(c, n, w, lb, vs, k, t):
  %Equal.sym(V.Code(), C.As.code(c, Nil{}), Con{x, Nil{}}, hc) : {V.go(_, n, w, lb, V.St(w, vs, k)) == Some{Out.stack(t, w, k)} : Maybe<&2, Vd.Wasm.Stack>}
  %K.some.inj(Out, Out.dead{}, t, e) : {V.go(Con{x, Nil{}}, n, w, lb, V.St(w, vs, k)) == Some{Out.stack(_, w, k)} : Maybe<&2, Vd.Wasm.Stack>}
  h

def tail.pops(m: Maybe<&2, List<&2, Bool>>, +t: Out, e: {Tail.after(m) == Some{t} : Maybe<&2, Out>}) -> K.P2({Some{Out.dead{}} == Some{t} : Maybe<&2, Out>}, {m == Some{K.Maybe.or_else(List<&2, Bool>, m, Nil{})} : Maybe<&2, List<&2, Bool>>}):
  match m:
    case Some{_}:
      (e, {==})
    case None{}:
      K.none.some(Out, K.P2({Some{Out.dead{}} == Some{t} : Maybe<&2, Out>}, {m == Some{K.Maybe.or_else(List<&2, Bool>, m, Nil{})} : Maybe<&2, List<&2, Bool>>}), t, e)

def tail(s: Maybe<&2, It.Ty>, +y: Bool, +n: V.Cn, +w: Bool, +lb: Labels(), +vs: List<&2, Bool>, +k: Nat, +t: Out, +f: U32, +h: {V.Cn.sig(n, f) == s : Maybe<&2, It.Ty>}, +e: {Tail.typed(s, w, vs) == Some{t} : Maybe<&2, Out>}) ->
  Sound([C.As.tail{y, f}], n, w, lb, vs, k, t):
  match s:
    case Some{It.Ty{+p, +v}}:
      +t1 = V.Pops(p, w, vs)
      +q = V.same.eq(v, w, when.ok(Sd.Bool.is_eq(v, w), Tail.after(V.Pops(p, v, vs)), t, e))
      {\{Tuple: e2 => hp => stop(Sx.Wasm.Instr.return_call{f}, n, w, lb, vs, k, t, [C.As.tail{y, f}], {==}, (%Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Vd.Wasm.valid.func(V.Cx(n, w, lb), f), V.Type.of(V.Cn.sig(n, f)), V.func(n, w, lb, f)) : {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.return_call(V.Cx(n, w, lb), _, V.St(w, vs, k)), t => V.go(Nil{}, n, w, lb, t)) == V.go(Nil{}, n, w, lb, V.Dead(w, k)) : Maybe<&2, Vd.Wasm.Stack>}; %Equal.sym(Maybe<&2, It.Ty>, V.Cn.sig(n, f), Some{It.Ty{p, w}}, (%q : {V.Cn.sig(n, f) == Some{It.Ty{p, _}} : Maybe<&2, It.Ty>}; h : {V.Cn.sig(n, f) == Some{It.Ty{p, w}} : Maybe<&2, It.Ty>})) : {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.return_call(V.Cx(n, w, lb), V.Type.of(_), V.St(w, vs, k)), t => V.go(Nil{}, n, w, lb, t)) == V.go(Nil{}, n, w, lb, V.Dead(w, k)) : Maybe<&2, Vd.Wasm.Stack>}; V.last(n, w, lb, k, Nil{}, It.replicate.of2(p, w), V.St(w, vs, k), K.Maybe.or_else(List<&2, Bool>, t1, Nil{}), V.pops(n, w, lb, p, w, vs, K.Maybe.or_else(List<&2, Bool>, t1, Nil{}), V.Ls(w, k), hp))), e2); \{}} : @r2: K.P2({Some{Out.dead{}} == Some{t} : Maybe<&2, Out>}, {t1 == Some{K.Maybe.or_else(List<&2, Bool>, t1, Nil{})} : Maybe<&2, List<&2, Bool>>}) -> Sound([C.As.tail{y, f}], n, w, lb, vs, k, t)}(tail.pops(t1, t, (%q : {Tail.after(V.Pops(p, _, vs)) == Some{t} : Maybe<&2, Out>}; when.r(Sd.Bool.is_eq(v, w), Tail.after(V.Pops(p, v, vs)), t, e) : {Tail.after(t1) == Some{t} : Maybe<&2, Out>})))
    case None{}:
      K.none.some(Out, Sound([C.As.tail{y, f}], n, w, lb, vs, k, t), t, e)

def goto(s: Maybe<&2, It.Ty>, +n: V.Cn, +w: Bool, +lb: Labels(), +vs: List<&2, Bool>, +k: Nat, +t: Out, +y: U32, +h: {V.Cn.type(n, y) == s : Maybe<&2, It.Ty>}, +e: {Tail.typed(s, w, vs) == Some{t} : Maybe<&2, Out>}) ->
  Sound([C.As.goto{y}], n, w, lb, Con{False{}, vs}, k, t):
  match s:
    case Some{It.Ty{+p, +v}}:
      -t6 = V.Cn.type(n, y)
      +t3 = V.Pops(p, w, vs)
      +t2 = Vd.Wasm.valid.i32()
      +t1 = V.St(w, Con{False{}, vs}, k)
      +q = V.same.eq(v, w, when.ok(Sd.Bool.is_eq(v, w), Tail.after(V.Pops(p, v, vs)), t, e))
      {\{Tuple: e2 => hp => stop(Sx.Wasm.Instr.return_call_indirect{0, y}, n, w, lb, Con{False{}, vs}, k, t, [C.As.goto{y}], {==}, (+ps = It.replicate.of2(p, w); -t5: Sx.Wasm.Functype = Sx.Wasm.Functype{ps, [It.Width.type(w)]}; -t4: Sx.Wasm.Functype = Sx.Wasm.Functype{List.append(&2, Sx.Wasm.Valtype, ps, [t2]), [It.Width.type(w)]}; +ft = Equal.trans(Maybe<&2, Sx.Wasm.Functype>, Vd.Wasm.valid.functype(V.Cx(n, w, lb), y), V.Type.of(t6), Some{t5}, {\{V.Cn: ts => _ => _ => _ => _ => _ => _ => V.types.at(ts, y); \{}} : @n2: V.Cn -> {Vd.Wasm.valid.functype(V.Cx(n2, w, lb), y) == V.Type.of(V.Cn.type(n2, y)) : Maybe<&2, Sx.Wasm.Functype>}}(n), (%{(%q : {t6 == Some{It.Ty{p, _}} : Maybe<&2, It.Ty>}; h : {t6 == Some{It.Ty{p, w}} : Maybe<&2, It.Ty>}) : {t6 == Some{It.Ty{p, w}} : Maybe<&2, It.Ty>}} : {V.Type.of(t6) == V.Type.of(_) : Maybe<&2, Sx.Wasm.Functype>}; {==})); %Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Vd.Wasm.valid.type(V.Cx(n, w, lb), Sx.Wasm.Instr.call_indirect{0, y}), Some{t4}, {\{V.Cn: ts2 => +canon2 => fs => +tl => ml => g => refs => h2 => Equal.cong(Maybe<&2, Sx.Wasm.Functype>, Maybe<&2, Sx.Wasm.Functype>, m2 => Vd.Wasm.valid.call_indirect.of(canon2, Some{Sx.Wasm.Tabletype{Sx.Wasm.Addrtype.i32{}, tl, True{}, Sx.Wasm.Heaptype.func{}}}, m2), Vd.Wasm.valid.functype(V.Cx(V.Cn{ts2, canon2, fs, tl, ml, g, refs}, w, lb), y), Some{t5}, h2); \{}} : @n4: V.Cn -> @h2: {Vd.Wasm.valid.functype(V.Cx(n4, w, lb), y) == Some{t5} : Maybe<&2, Sx.Wasm.Functype>} -> {Vd.Wasm.valid.type(V.Cx(n4, w, lb), Sx.Wasm.Instr.call_indirect{0, y}) == Some{t4} : Maybe<&2, Sx.Wasm.Functype>}}(n, ft)) : {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.return_call(V.Cx(n, w, lb), _, t1), s => V.go(Nil{}, n, w, lb, s)) == V.go(Nil{}, n, w, lb, V.Dead(w, k)) : Maybe<&2, Vd.Wasm.Stack>}; V.last(n, w, lb, k, Nil{}, List.append(&2, Sx.Wasm.Valtype, ps, [t2]), t1, K.Maybe.or_else(List<&2, Bool>, t3, Nil{}), (%V.pops(n, w, lb, p, w, vs, K.Maybe.or_else(List<&2, Bool>, t3, Nil{}), V.Ls(w, k), hp) : {Vd.Wasm.valid.pops(V.Cx(n, w, lb), t1, List.append(&2, Sx.Wasm.Valtype, ps, [t2])) == _ : Maybe<&2, Vd.Wasm.Stack>}; {\{V.Cn: _ => canon => _ => _ => _ => _ => _ => (%V.rev.snoc(ps, t2, Nil{}) : {Vd.Wasm.valid.pops.go(canon, List.reverse(&2, Sx.Wasm.Valtype, List.append(&2, Sx.Wasm.Valtype, ps, [t2])), t1) == Vd.Wasm.valid.pops.go(canon, _, t1) : Maybe<&2, Vd.Wasm.Stack>}; {==}); \{}} : @n3: V.Cn -> {Vd.Wasm.valid.pops(V.Cx(n3, w, lb), t1, List.append(&2, Sx.Wasm.Valtype, ps, [t2])) == Vd.Wasm.valid.pops(V.Cx(n3, w, lb), V.St(w, vs, k), ps) : Maybe<&2, Vd.Wasm.Stack>}}(n)))), e2); \{}} : @r2: K.P2({Some{Out.dead{}} == Some{t} : Maybe<&2, Out>}, {t3 == Some{K.Maybe.or_else(List<&2, Bool>, t3, Nil{})} : Maybe<&2, List<&2, Bool>>}) -> Sound([C.As.goto{y}], n, w, lb, Con{False{}, vs}, k, t)}(tail.pops(t3, t, (%q : {Tail.after(V.Pops(p, _, vs)) == Some{t} : Maybe<&2, Out>}; when.r(Sd.Bool.is_eq(v, w), Tail.after(V.Pops(p, v, vs)), t, e) : {Tail.after(t3) == Some{t} : Maybe<&2, Out>})))
    case None{}:
      K.none.some(Out, Sound([C.As.goto{y}], n, w, lb, Con{False{}, vs}, k, t), t, e)

# Operations on floats
# --------------------

def flo(two: Bool, w: Bool, vs: List<&2, Bool>, +o: F32.Flo, +i: U32, +n: V.Cn, +lb: Labels(), +k: Nat, +t: Out, +rest: List<&2, C.As>, h: {F32.Flo.is_two(o) == two : Bool}, hi: V.InLocals(i, k),
  e: {Flo.typed(two, w, vs, r => As.typed(rest, n, w, lb, r)) == Some{t} : Maybe<&2, Out>}, ih: @us: List<&2, Bool> -> @d: {As.typed(rest, n, w, lb, us) == Some{t} : Maybe<&2, Out>} -> Sound(rest, n, w, lb, us, k, t)) ->
  Sound(Con{C.As.flo{o, i}, rest}, n, w, lb, vs, k, t):
  match two w vs:
    case True{} True{} Con{True{}, Con{True{}, +us}}:
      -t2 = V.go(C.As.code(rest, Nil{}), n, two, lb, V.St(two, Con{two, us}, k))
      -t1 = V.go(C.code.code(o, i, rest), n, two, lb, V.St(two, Con{two, Con{two, us}}, k))
      %ih(Con{two, us}, e) : {t1 == _ : Maybe<&2, Vd.Wasm.Stack>}
      (%h : {V.go(C.code.code(o, i, rest), n, two, lb, V.St(two, Fv.Takes(_, us), k)) == t2 : Maybe<&2, Vd.Wasm.Stack>};
         Fv.code(o, n, i, lb, k, us, C.As.code(rest, Nil{}), hi)
         : {t1 == t2 : Maybe<&2, Vd.Wasm.Stack>})
    case False{} True{} Con{True{}, +us}:
      -t4 = V.go(C.As.code(rest, Nil{}), n, w, lb, V.St(w, Con{w, us}, k))
      -t3 = V.go(C.code.code(o, i, rest), n, w, lb, V.St(w, Con{w, us}, k))
      %ih(Con{w, us}, e) : {t3 == _ : Maybe<&2, Vd.Wasm.Stack>}
      (%h : {V.go(C.code.code(o, i, rest), n, w, lb, V.St(w, Fv.Takes(_, us), k)) == t4 : Maybe<&2, Vd.Wasm.Stack>};
         Fv.code(o, n, i, lb, k, us, C.As.code(rest, Nil{}), hi)
         : {t3 == t4 : Maybe<&2, Vd.Wasm.Stack>})
    case True{} True{} Nil{}:
      K.none.some(Out, Sound(Con{C.As.flo{o, i}, rest}, n, two, lb, vs, k, t), t, e)
    case True{} True{} Con{False{}, +us}:
      K.none.some(Out, Sound(Con{C.As.flo{o, i}, rest}, n, two, lb, vs, k, t), t, e)
    case True{} True{} Con{True{}, Nil{}}:
      K.none.some(Out, Sound(Con{C.As.flo{o, i}, rest}, n, two, lb, Con{two, Nil{}}, k, t), t, e)
    case True{} True{} Con{True{}, Con{False{}, +us}}:
      K.none.some(Out, Sound(Con{C.As.flo{o, i}, rest}, n, two, lb, Con{two, Con{False{}, us}}, k, t), t, e)
    case True{} False{} +us:
      K.none.some(Out, Sound(Con{C.As.flo{o, i}, rest}, n, w, lb, us, k, t), t, e)
    case False{} True{} Nil{}:
      K.none.some(Out, Sound(Con{C.As.flo{o, i}, rest}, n, w, lb, vs, k, t), t, e)
    case False{} True{} Con{False{}, +us}:
      K.none.some(Out, Sound(Con{C.As.flo{o, i}, rest}, n, w, lb, Con{two, us}, k, t), t, e)
    case False{} False{} +us:
      K.none.some(Out, Sound(Con{C.As.flo{o, i}, rest}, n, two, lb, us, k, t), t, e)

# Blocks
# ------

def block.one(r: Maybe<&2, Out>, +a: List<&2, C.As>, +n: V.Cn, +w: Bool, +lb: Labels(), +k: Nat, h: K.Yes(Ends.one(r, True{})), e: {As.typed(a, n, w, Con{[C.i64()], lb}, Nil{}) == r : Maybe<&2, Out>},
  ih: @t: Out -> @d: {As.typed(a, n, w, Con{[C.i64()], lb}, Nil{}) == Some{t} : Maybe<&2, Out>} -> Sound(a, n, w, Con{[C.i64()], lb}, Nil{}, k, t)) -> K.Yes(V.Block(C.As.code(a, Nil{}), n, w, lb, k, [C.i64()])):
  match r:
    case Some{Out.live{Con{True{}, Nil{}}}}:
      %Equal.sym(Maybe<&2, Vd.Wasm.Stack>, V.go(C.As.code(a, Nil{}), n, w, Con{[C.i64()], lb}, V.St(w, Nil{}, k)), Some{V.St(w, [True{}], k)}, ih(Out.live{[True{}]}, e)) :
        K.Yes(Vd.Wasm.valid.is_end(V.Cx(n, w, Con{[C.i64()], lb}), _, [C.i64()]))
      {==}
    case Some{Out.dead{}}:
      %Equal.sym(Maybe<&2, Vd.Wasm.Stack>, V.go(C.As.code(a, Nil{}), n, w, Con{[C.i64()], lb}, V.St(w, Nil{}, k)), Some{V.Dead(w, k)}, ih(Out.dead{}, e)) :
        K.Yes(Vd.Wasm.valid.is_end(V.Cx(n, w, Con{[C.i64()], lb}), _, [C.i64()]))
      {==}
    case Some{Out.live{Nil{}}}:
      K.ff(K.Yes(V.Block(C.As.code(a, Nil{}), n, w, lb, k, [C.i64()])), h)
    case Some{Out.live{Con{False{}, Nil{}}}}:
      K.ff(K.Yes(V.Block(C.As.code(a, Nil{}), n, w, lb, k, [C.i64()])), h)
    case Some{Out.live{Con{_, Con{_, _}}}}:
      K.ff(K.Yes(V.Block(C.As.code(a, Nil{}), n, w, lb, k, [C.i64()])), h)
    case None{}:
      K.ff(K.Yes(V.Block(C.As.code(a, Nil{}), n, w, lb, k, [C.i64()])), h)

def block.loop(r: Maybe<&2, Out>, +a: List<&2, C.As>, +n: V.Cn, +w: Bool, +lb: Labels(), +k: Nat, h: K.Yes(Ends.one(r, True{})), e: {As.typed(a, n, w, Con{Nil{}, lb}, Nil{}) == r : Maybe<&2, Out>},
  ih: @t: Out -> @d: {As.typed(a, n, w, Con{Nil{}, lb}, Nil{}) == Some{t} : Maybe<&2, Out>} -> Sound(a, n, w, Con{Nil{}, lb}, Nil{}, k, t)) -> K.Yes(V.Round(C.As.code(a, Nil{}), n, w, lb, k)):
  match r:
    case Some{Out.live{Con{True{}, Nil{}}}}:
      %Equal.sym(Maybe<&2, Vd.Wasm.Stack>, V.go(C.As.code(a, Nil{}), n, w, Con{Nil{}, lb}, V.St(w, Nil{}, k)), Some{V.St(w, [True{}], k)}, ih(Out.live{[True{}]}, e)) :
        K.Yes(Vd.Wasm.valid.is_end(V.Cx(n, w, Con{Nil{}, lb}), _, [C.i64()]))
      {==}
    case Some{Out.dead{}}:
      %Equal.sym(Maybe<&2, Vd.Wasm.Stack>, V.go(C.As.code(a, Nil{}), n, w, Con{Nil{}, lb}, V.St(w, Nil{}, k)), Some{V.Dead(w, k)}, ih(Out.dead{}, e)) :
        K.Yes(Vd.Wasm.valid.is_end(V.Cx(n, w, Con{Nil{}, lb}), _, [C.i64()]))
      {==}
    case Some{Out.live{Nil{}}}:
      K.ff(K.Yes(V.Round(C.As.code(a, Nil{}), n, w, lb, k)), h)
    case Some{Out.live{Con{False{}, Nil{}}}}:
      K.ff(K.Yes(V.Round(C.As.code(a, Nil{}), n, w, lb, k)), h)
    case Some{Out.live{Con{_, Con{_, _}}}}:
      K.ff(K.Yes(V.Round(C.As.code(a, Nil{}), n, w, lb, k)), h)
    case None{}:
      K.ff(K.Yes(V.Round(C.As.code(a, Nil{}), n, w, lb, k)), h)

def block.none(r: Maybe<&2, Out>, +a: List<&2, C.As>, +n: V.Cn, +w: Bool, +lb: Labels(), +k: Nat, h: K.Yes(Ends.none(r)), e: {As.typed(a, n, w, Con{Nil{}, lb}, Nil{}) == r : Maybe<&2, Out>},
  ih: @t: Out -> @d: {As.typed(a, n, w, Con{Nil{}, lb}, Nil{}) == Some{t} : Maybe<&2, Out>} -> Sound(a, n, w, Con{Nil{}, lb}, Nil{}, k, t)) -> K.Yes(V.Block(C.As.code(a, Nil{}), n, w, lb, k, Nil{})):
  match r:
    case Some{Out.live{Nil{}}}:
      %Equal.sym(Maybe<&2, Vd.Wasm.Stack>, V.go(C.As.code(a, Nil{}), n, w, Con{Nil{}, lb}, V.St(w, Nil{}, k)), Some{V.St(w, Nil{}, k)}, ih(Out.live{Nil{}}, e)) :
        K.Yes(Vd.Wasm.valid.is_end(V.Cx(n, w, Con{Nil{}, lb}), _, Nil{}))
      {==}
    case Some{Out.dead{}}:
      %Equal.sym(Maybe<&2, Vd.Wasm.Stack>, V.go(C.As.code(a, Nil{}), n, w, Con{Nil{}, lb}, V.St(w, Nil{}, k)), Some{V.Dead(w, k)}, ih(Out.dead{}, e)) :
        K.Yes(Vd.Wasm.valid.is_end(V.Cx(n, w, Con{Nil{}, lb}), _, Nil{}))
      {==}
    case Some{Out.live{Con{_, _}}}:
      K.ff(K.Yes(V.Block(C.As.code(a, Nil{}), n, w, lb, k, Nil{})), h)
    case None{}:
      K.ff(K.Yes(V.Block(C.As.code(a, Nil{}), n, w, lb, k, Nil{})), h)

def reg.in(n: V.Cn, +i: U32, h: K.Yes(Reg.seen(i, n))) -> V.InGlobals(i, n):
  match n:
    case V.Cn{_, _, _, _, _, _, _}:
      h

# a local.set, or a local.tee, of an operand as wide as the locals
def set(b: Bool, +n: V.Cn, w: Bool, +lb: Labels(), +vs: List<&2, Bool>, +k: Nat, +r: V.Code(), +i: U32, +h: V.InLocals(i, k), g: K.Yes(Sd.Bool.is_eq(b, w))) ->
  {V.go(Con{Sx.Wasm.Instr.local_set{i}, r}, n, w, lb, V.St(w, Con{b, vs}, k)) == V.go(r, n, w, lb, V.St(w, vs, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match b w:
    case True{} True{}:
      V.set(i, n, b, lb, vs, k, r, h)
    case False{} False{}:
      V.set(i, n, b, lb, vs, k, r, h)
    case True{} False{}:
      K.ff({V.go(Con{Sx.Wasm.Instr.local_set{i}, r}, n, w, lb, V.St(w, Con{b, vs}, k)) == V.go(r, n, w, lb, V.St(w, vs, k)) : Maybe<&2, Vd.Wasm.Stack>}, g)
    case False{} True{}:
      K.ff({V.go(Con{Sx.Wasm.Instr.local_set{i}, r}, n, w, lb, V.St(w, Con{b, vs}, k)) == V.go(r, n, w, lb, V.St(w, vs, k)) : Maybe<&2, Vd.Wasm.Stack>}, g)

def tee(b: Bool, +n: V.Cn, w: Bool, +lb: Labels(), +vs: List<&2, Bool>, +k: Nat, +r: V.Code(), +i: U32, +h: V.InLocals(i, k), g: K.Yes(Sd.Bool.is_eq(b, w))) ->
  {V.go(Con{Sx.Wasm.Instr.local_tee{i}, r}, n, w, lb, V.St(w, Con{b, vs}, k)) == V.go(r, n, w, lb, V.St(w, Con{w, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match b w:
    case True{} True{}:
      V.tee(i, n, b, lb, vs, k, r, h)
    case False{} False{}:
      V.tee(i, n, b, lb, vs, k, r, h)
    case True{} False{}:
      K.ff({V.go(Con{Sx.Wasm.Instr.local_tee{i}, r}, n, w, lb, V.St(w, Con{b, vs}, k)) == V.go(r, n, w, lb, V.St(w, Con{w, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}, g)
    case False{} True{}:
      K.ff({V.go(Con{Sx.Wasm.Instr.local_tee{i}, r}, n, w, lb, V.St(w, Con{b, vs}, k)) == V.go(r, n, w, lb, V.St(w, Con{w, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}, g)

# All of it
# ---------

# the validator agrees with the check
def sound(xs: List<&2, C.As>, +n: V.Cn, +w: Bool, +lb: Labels(), vs: List<&2, Bool>, +k: Nat, +t: Out, +hs: K.Yes(As.seen(xs, n, k)), +e: {As.typed(xs, n, w, lb, vs) == Some{t} : Maybe<&2, Out>}) -> Sound(xs, n, w, lb, vs, k, t):
  match xs vs:
    case Nil{} +us:
      %K.some.inj(Out, Out.live{us}, t, e) : {V.go(xs, n, w, lb, V.St(w, us, k)) == Some{Out.stack(_, w, k)} : Maybe<&2, Vd.Wasm.Stack>}
      {==}
    case Con{C.As.op{C.Op.drop{}}, +rest} Con{+b, +us}:
      step(C.Op.instr(C.Op.drop{}), rest, n, w, lb, vs, us, k, t, xs, {==}, V.drop(b, n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, us, k, t, hs, e))
    case Con{C.As.op{C.Op.drop{}}, +rest} Nil{}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.op{C.Op.select{}}, +rest} Con{False{}, Con{True{}, Con{True{}, +us}}}:
      step(C.Op.instr(C.Op.select{}), rest, n, w, lb, vs, Con{True{}, us}, k, t, xs, {==}, V.select(n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{True{}, us}, k, t, hs, e))
    case Con{C.As.op{C.Op.select{}}, +rest} Nil{}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.op{C.Op.select{}}, +rest} Con{True{}, +us}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.op{C.Op.select{}}, +rest} Con{False{}, Nil{}}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.op{C.Op.select{}}, +rest} Con{False{}, Con{False{}, +us}}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.op{C.Op.select{}}, +rest} Con{False{}, Con{True{}, Nil{}}}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.op{C.Op.select{}}, +rest} Con{False{}, Con{True{}, Con{False{}, +us}}}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.op{C.Op.eqz{}}, +rest} Con{True{}, +us}:
      step(C.Op.instr(C.Op.eqz{}), rest, n, w, lb, vs, Con{False{}, us}, k, t, xs, {==}, V.eqz(n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{False{}, us}, k, t, hs, e))
    case Con{C.As.op{C.Op.eqz{}}, +rest} Nil{}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.op{C.Op.eqz{}}, +rest} Con{False{}, +us}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.op{C.Op.un{+o}}, +rest} Con{True{}, +us}:
      +t1 = Vd.Wasm.valid.is_unop(Sx.Wasm.Numtype.i64{}, o)
      step(C.Op.instr(C.Op.un{o}), rest, n, w, lb, vs, vs, k, t, xs, {==}, V.un(o, n, w, lb, us, k, C.As.code(rest, Nil{}), when.ok(t1, As.typed(rest, n, w, lb, vs), t, e)), sound(rest, n, w, lb, vs, k, t, hs, when.r(t1, As.typed(rest, n, w, lb, vs), t, e)))
    case Con{C.As.op{C.Op.un{+o}}, +rest} Nil{}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.op{C.Op.un{+o}}, +rest} Con{False{}, +us}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.op{C.Op.bin{+o}}, +rest} Con{True{}, Con{True{}, +us}}:
      step(C.Op.instr(C.Op.bin{o}), rest, n, w, lb, vs, Con{True{}, us}, k, t, xs, {==}, V.bin(o, n, w, lb, us, k, C.As.code(rest, Nil{}), when.ok(Vd.Wasm.valid.is_binop(True{}, o), As.typed(rest, n, w, lb, Con{True{}, us}), t, e)), sound(rest, n, w, lb, Con{True{}, us}, k, t, hs, when.r(Vd.Wasm.valid.is_binop(True{}, o), As.typed(rest, n, w, lb, Con{True{}, us}), t, e)))
    case Con{C.As.op{C.Op.bin{+o}}, +rest} Nil{}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.op{C.Op.bin{+o}}, +rest} Con{False{}, +us}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.op{C.Op.bin{+o}}, +rest} Con{True{}, Nil{}}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.op{C.Op.bin{+o}}, +rest} Con{True{}, Con{False{}, +us}}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.op{C.Op.rel{+o}}, +rest} Con{True{}, Con{True{}, +us}}:
      step(C.Op.instr(C.Op.rel{o}), rest, n, w, lb, vs, Con{False{}, us}, k, t, xs, {==}, V.rel(o, n, w, lb, us, k, C.As.code(rest, Nil{}), when.ok(Vd.Wasm.valid.is_relop(True{}, o), As.typed(rest, n, w, lb, Con{False{}, us}), t, e)), sound(rest, n, w, lb, Con{False{}, us}, k, t, hs, when.r(Vd.Wasm.valid.is_relop(True{}, o), As.typed(rest, n, w, lb, Con{False{}, us}), t, e)))
    case Con{C.As.op{C.Op.rel{+o}}, +rest} Nil{}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.op{C.Op.rel{+o}}, +rest} Con{False{}, +us}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.op{C.Op.rel{+o}}, +rest} Con{True{}, Nil{}}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.op{C.Op.rel{+o}}, +rest} Con{True{}, Con{False{}, +us}}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.op{C.Op.eqz32{}}, +rest} Con{False{}, +us}:
      step(C.Op.instr(C.Op.eqz32{}), rest, n, w, lb, vs, vs, k, t, xs, {==}, V.eqz32(n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, vs, k, t, hs, e))
    case Con{C.As.op{C.Op.eqz32{}}, +rest} Nil{}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.op{C.Op.eqz32{}}, +rest} Con{True{}, +us}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.op{C.Op.bin32{+o}}, +rest} Con{False{}, Con{False{}, +us}}:
      step(C.Op.instr(C.Op.bin32{o}), rest, n, w, lb, vs, Con{False{}, us}, k, t, xs, {==}, V.bin32(o, n, w, lb, us, k, C.As.code(rest, Nil{}), when.ok(Vd.Wasm.valid.is_binop(True{}, o), As.typed(rest, n, w, lb, Con{False{}, us}), t, e)), sound(rest, n, w, lb, Con{False{}, us}, k, t, hs, when.r(Vd.Wasm.valid.is_binop(True{}, o), As.typed(rest, n, w, lb, Con{False{}, us}), t, e)))
    case Con{C.As.op{C.Op.bin32{+o}}, +rest} Nil{}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.op{C.Op.bin32{+o}}, +rest} Con{True{}, +us}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.op{C.Op.bin32{+o}}, +rest} Con{False{}, Nil{}}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.op{C.Op.bin32{+o}}, +rest} Con{False{}, Con{True{}, +us}}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.op{C.Op.rel32{+o}}, +rest} Con{False{}, Con{False{}, +us}}:
      step(C.Op.instr(C.Op.rel32{o}), rest, n, w, lb, vs, Con{False{}, us}, k, t, xs, {==}, V.rel32(o, n, w, lb, us, k, C.As.code(rest, Nil{}), when.ok(Vd.Wasm.valid.is_relop(True{}, o), As.typed(rest, n, w, lb, Con{False{}, us}), t, e)), sound(rest, n, w, lb, Con{False{}, us}, k, t, hs, when.r(Vd.Wasm.valid.is_relop(True{}, o), As.typed(rest, n, w, lb, Con{False{}, us}), t, e)))
    case Con{C.As.op{C.Op.rel32{+o}}, +rest} Nil{}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.op{C.Op.rel32{+o}}, +rest} Con{True{}, +us}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.op{C.Op.rel32{+o}}, +rest} Con{False{}, Nil{}}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.op{C.Op.rel32{+o}}, +rest} Con{False{}, Con{True{}, +us}}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.op{C.Op.wrap{}}, +rest} Con{True{}, +us}:
      step(C.Op.instr(C.Op.wrap{}), rest, n, w, lb, vs, Con{False{}, us}, k, t, xs, {==}, V.wrap(n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{False{}, us}, k, t, hs, e))
    case Con{C.As.op{C.Op.wrap{}}, +rest} Nil{}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.op{C.Op.wrap{}}, +rest} Con{False{}, +us}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.op{C.Op.extend{+s}}, +rest} Con{False{}, +us}:
      step(C.Op.instr(C.Op.extend{s}), rest, n, w, lb, vs, Con{True{}, us}, k, t, xs, {==}, V.extend(s, n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{True{}, us}, k, t, hs, e))
    case Con{C.As.op{C.Op.extend{+s}}, +rest} Nil{}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.op{C.Op.extend{+s}}, +rest} Con{True{}, +us}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.i32{+x}, +rest} +us:
      step(Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{x}}, rest, n, w, lb, us, Con{False{}, us}, k, t, xs, {==}, V.const32(x, n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{False{}, us}, k, t, hs, e))
    case Con{C.As.i64{+hi, +lo}, +rest} +us:
      step(H.const.i64(hi, lo), rest, n, w, lb, us, Con{True{}, us}, k, t, xs, {==}, V.const64(H.W64(hi, lo), n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{True{}, us}, k, t, hs, e))
    case Con{C.As.ten{+hi, +lo}, +rest} +us:
      step(H.const.i64(hi, lo), rest, n, w, lb, us, Con{True{}, us}, k, t, xs, {==}, V.const64(H.W64(hi, lo), n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{True{}, us}, k, t, hs, e))
    case Con{C.As.low{+hi, +lo}, +rest} +us:
      step(H.const.i64(hi, lo), rest, n, w, lb, us, Con{True{}, us}, k, t, xs, {==}, V.const64(H.W64(hi, lo), n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{True{}, us}, k, t, hs, e))
    case Con{C.As.four{+x}, +rest} +us:
      step(Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(0, x)}}, rest, n, w, lb, us, Con{True{}, us}, k, t, xs, {==}, V.const64(H.W64(0, x), n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{True{}, us}, k, t, hs, e))
    case Con{C.As.mask{+m}, +rest} +us:
      step(Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{C.Mask.word(m)}}, rest, n, w, lb, us, Con{True{}, us}, k, t, xs, {==}, V.const64(C.Mask.word(m), n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, Con{True{}, us}, k, t, hs, e))
    case Con{C.As.reg{+i}, +rest} +us:
      step(Sx.Wasm.Instr.global_get{i}, rest, n, w, lb, us, Con{True{}, us}, k, t, xs, {==}, V.reg(i, n, w, lb, us, k, C.As.code(rest, Nil{}), reg.in(n, i, K.and.l(Reg.seen(i, n), As.seen(rest, n, k), hs))), sound(rest, n, w, lb, Con{True{}, us}, k, t, K.and.r(Reg.seen(i, n), As.seen(rest, n, k), hs), e))
    case Con{C.As.reg_set{+i}, +rest} Con{True{}, +us}:
      step(Sx.Wasm.Instr.global_set{i}, rest, n, w, lb, vs, us, k, t, xs, {==}, V.reg_set(i, n, w, lb, us, k, C.As.code(rest, Nil{}), reg.in(n, i, K.and.l(Reg.seen(i, n), As.seen(rest, n, k), hs))), sound(rest, n, w, lb, us, k, t, K.and.r(Reg.seen(i, n), As.seen(rest, n, k), hs), e))
    case Con{C.As.reg_set{+i}, +rest} Nil{}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.reg_set{+i}, +rest} Con{False{}, +us}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.load{+o}, +rest} Con{False{}, +us}:
      step(Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(o)}, rest, n, w, lb, vs, Con{True{}, us}, k, t, xs, {==}, (%V.arg8.is(o) : {V.go(Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, _}, C.As.code(rest, Nil{})}, n, w, lb, V.St(w, Con{False{}, us}, k)) == V.go(C.As.code(rest, Nil{}), n, w, lb, V.St(w, Con{True{}, us}, k)) : Maybe<&2, Vd.Wasm.Stack>}; V.load.at(None{}, 64n, 3, H.W64(0, o), n, w, lb, us, k, C.As.code(rest, Nil{}), {==}, V.aligned8(), V.offset(o))), sound(rest, n, w, lb, Con{True{}, us}, k, t, hs, e))
    case Con{C.As.load{+o}, +rest} Nil{}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.load{+o}, +rest} Con{True{}, +us}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.store{+o}, +rest} Con{True{}, Con{False{}, +us}}:
      step(Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(o)}, rest, n, w, lb, vs, us, k, t, xs, {==}, (%V.arg8.is(o) : {V.go(Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, _}, C.As.code(rest, Nil{})}, n, w, lb, V.St(w, Con{True{}, Con{False{}, us}}, k)) == V.go(C.As.code(rest, Nil{}), n, w, lb, V.St(w, us, k)) : Maybe<&2, Vd.Wasm.Stack>}; V.store.at(None{}, 64n, 3, H.W64(0, o), n, w, lb, us, k, C.As.code(rest, Nil{}), {==}, V.aligned8(), V.offset(o))), sound(rest, n, w, lb, us, k, t, hs, e))
    case Con{C.As.store{+o}, +rest} Nil{}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.store{+o}, +rest} Con{False{}, +us}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.store{+o}, +rest} Con{True{}, Nil{}}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.store{+o}, +rest} Con{True{}, Con{True{}, +us}}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.load8{}, +rest} Con{False{}, +us}:
      step(C.load.i64(), rest, n, w, lb, vs, Con{True{}, us}, k, t, xs, {==}, (%V.arg1.is() : {V.go(Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{8n, False{}}}, _}, C.As.code(rest, Nil{})}, n, w, lb, V.St(w, Con{False{}, us}, k)) == V.go(C.As.code(rest, Nil{}), n, w, lb, V.St(w, Con{True{}, us}, k)) : Maybe<&2, Vd.Wasm.Stack>}; V.load.at(Some{Sx.Wasm.Pack{8n, False{}}}, 8n, 0, H.W64(0, 0), n, w, lb, us, k, C.As.code(rest, Nil{}), {==}, V.aligned1(), V.offset(0))), sound(rest, n, w, lb, Con{True{}, us}, k, t, hs, e))
    case Con{C.As.load8{}, +rest} Nil{}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.load8{}, +rest} Con{True{}, +us}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.store8{}, +rest} Con{True{}, Con{False{}, +us}}:
      step(C.store.i64(), rest, n, w, lb, vs, us, k, t, xs, {==}, (%V.arg1.is() : {V.go(Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{8n}, _}, C.As.code(rest, Nil{})}, n, w, lb, V.St(w, Con{True{}, Con{False{}, us}}, k)) == V.go(C.As.code(rest, Nil{}), n, w, lb, V.St(w, us, k)) : Maybe<&2, Vd.Wasm.Stack>}; V.store.at(Some{8n}, 8n, 0, H.W64(0, 0), n, w, lb, us, k, C.As.code(rest, Nil{}), {==}, V.aligned1(), V.offset(0))), sound(rest, n, w, lb, us, k, t, hs, e))
    case Con{C.As.store8{}, +rest} Nil{}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.store8{}, +rest} Con{False{}, +us}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.store8{}, +rest} Con{True{}, Nil{}}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.store8{}, +rest} Con{True{}, Con{True{}, +us}}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.grow{}, +rest} Con{False{}, +us}:
      step(Sx.Wasm.Instr.memory_grow{0}, rest, n, w, lb, vs, vs, k, t, xs, {==}, V.grow(n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, vs, k, t, hs, e))
    case Con{C.As.grow{}, +rest} Nil{}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.grow{}, +rest} Con{True{}, +us}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.far_load{}, +rest} Con{False{}, +us}:
      -t6 = Vd.Wasm.valid.is_offset(Sx.Wasm.Addrtype.i32{}, H.W64(0, 0))
      -t5 = V.St(w, Con{True{}, us}, k)
      -t4 = V.St(w, Con{False{}, us}, k)
      -t3 = C.As.code(rest, Nil{})
      step(C.load.far(), rest, n, w, lb, vs, Con{True{}, us}, k, t, xs, {==}, (%V.arg.far.is() : {V.go(Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, _}, t3}, n, w, lb, t4) == V.go(t3, n, w, lb, t5) : Maybe<&2, Vd.Wasm.Stack>}; {\{V.Cn: +ts => +canon => +fs => +tl => +ml => +g => +refs => (-t2: V.Cn = V.Cn{ts, canon, fs, tl, ml, g, refs}; -t8 = V.Cx(t2, w, lb); -t7 = V.go(t3, t2, w, lb, t5); (%Equal.sym(Maybe<&2, Nat>, Vd.Wasm.valid.pack(Sx.Wasm.Numtype.i64{}, Vd.Wasm.valid.pack.bits(None{})), Some{64n}, {==}) : {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(t8, Vd.Wasm.valid.memop(t8, Sx.Wasm.Memarg{1, 3, H.W64(0, 0)}, _, at => Sx.Wasm.Functype{[at], [Te.num.i64()]}), t4), s => V.go(t3, t2, w, lb, s)) == t7 : Maybe<&2, Vd.Wasm.Stack>}; %Equal.sym(Bool, Vd.Wasm.valid.is_align(3, 64n), True{}, V.aligned8()) : {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(t8, Vd.Wasm.valid.when(Sx.Wasm.Functype, Bool.and(_, t6), Sx.Wasm.Functype{[Vd.Wasm.valid.i32()], [Te.num.i64()]}), t4), s => V.go(t3, t2, w, lb, s)) == t7 : Maybe<&2, Vd.Wasm.Stack>}; %Equal.sym(Bool, t6, True{}, V.offset(0)) : {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(t8, Vd.Wasm.valid.when(Sx.Wasm.Functype, _, Sx.Wasm.Functype{[Vd.Wasm.valid.i32()], [Te.num.i64()]}), t4), s => V.go(t3, t2, w, lb, s)) == t7 : Maybe<&2, Vd.Wasm.Stack>}; {==})); \{}} : @n2: V.Cn -> {V.go(Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{1, 3, H.W64(0, 0)}}, t3}, n2, w, lb, t4) == V.go(t3, n2, w, lb, t5) : Maybe<&2, Vd.Wasm.Stack>}}(n)), sound(rest, n, w, lb, Con{True{}, us}, k, t, hs, e))
    case Con{C.As.far_load{}, +rest} Nil{}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.far_load{}, +rest} Con{True{}, +us}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.far_store{}, +rest} Con{True{}, Con{False{}, +us}}:
      -t13 = Vd.Wasm.valid.is_offset(Sx.Wasm.Addrtype.i32{}, H.W64(0, 0))
      -t11 = V.St(w, Con{True{}, Con{False{}, us}}, k)
      -t10 = C.As.code(rest, Nil{})
      step(C.store.far(), rest, n, w, lb, vs, us, k, t, xs, {==}, (%V.arg.far.is() : {V.go(Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, _}, t10}, n, w, lb, t11) == V.go(t10, n, w, lb, V.St(w, us, k)) : Maybe<&2, Vd.Wasm.Stack>}; {\{V.Cn: +ts => +canon => +fs => +tl => +ml => +g => +refs => (-t9: V.Cn = V.Cn{ts, canon, fs, tl, ml, g, refs}; -t14 = V.Cx(t9, w, lb); -t12 = V.go(t10, t9, w, lb, V.St(w, us, k)); (%Equal.sym(Maybe<&2, Nat>, Vd.Wasm.valid.pack(Sx.Wasm.Numtype.i64{}, None{}), Some{64n}, {==}) : {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(t14, Vd.Wasm.valid.memop(t14, Sx.Wasm.Memarg{1, 3, H.W64(0, 0)}, _, at => Sx.Wasm.Functype{[at, Te.num.i64()], []}), t11), s => V.go(t10, t9, w, lb, s)) == t12 : Maybe<&2, Vd.Wasm.Stack>}; %Equal.sym(Bool, Vd.Wasm.valid.is_align(3, 64n), True{}, V.aligned8()) : {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(t14, Vd.Wasm.valid.when(Sx.Wasm.Functype, Bool.and(_, t13), Sx.Wasm.Functype{[Vd.Wasm.valid.i32(), Te.num.i64()], []}), t11), s => V.go(t10, t9, w, lb, s)) == t12 : Maybe<&2, Vd.Wasm.Stack>}; %Equal.sym(Bool, t13, True{}, V.offset(0)) : {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(t14, Vd.Wasm.valid.when(Sx.Wasm.Functype, _, Sx.Wasm.Functype{[Vd.Wasm.valid.i32(), Te.num.i64()], []}), t11), s => V.go(t10, t9, w, lb, s)) == t12 : Maybe<&2, Vd.Wasm.Stack>}; {==})); \{}} : @n2: V.Cn -> {V.go(Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{1, 3, H.W64(0, 0)}}, t10}, n2, w, lb, t11) == V.go(t10, n2, w, lb, V.St(w, us, k)) : Maybe<&2, Vd.Wasm.Stack>}}(n)), sound(rest, n, w, lb, us, k, t, hs, e))
    case Con{C.As.far_store{}, +rest} Nil{}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.far_store{}, +rest} Con{False{}, +us}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.far_store{}, +rest} Con{True{}, Nil{}}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.far_store{}, +rest} Con{True{}, Con{True{}, +us}}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.far_grow{}, +rest} Con{False{}, +us}:
      step(Sx.Wasm.Instr.memory_grow{1}, rest, n, w, lb, vs, vs, k, t, xs, {==}, V.far_grow(n, w, lb, us, k, C.As.code(rest, Nil{})), sound(rest, n, w, lb, vs, k, t, hs, e))
    case Con{C.As.far_grow{}, +rest} Nil{}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.far_grow{}, +rest} Con{True{}, +us}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.set{+i}, +rest} Con{+b, +us}:
      step(Sx.Wasm.Instr.local_set{i}, rest, n, w, lb, vs, us, k, t, xs, {==}, set(b, n, w, lb, us, k, C.As.code(rest, Nil{}), i, K.and.l(Nat.is_lt(U32.to_nat(i), k), As.seen(rest, n, k), hs), when.ok(Sd.Bool.is_eq(b, w), As.typed(rest, n, w, lb, us), t, e)),
        sound(rest, n, w, lb, us, k, t, K.and.r(Nat.is_lt(U32.to_nat(i), k), As.seen(rest, n, k), hs), when.r(Sd.Bool.is_eq(b, w), As.typed(rest, n, w, lb, us), t, e)))
    case Con{C.As.set{+i}, +rest} Nil{}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.tee{+i}, +rest} Con{+b, +us}:
      step(Sx.Wasm.Instr.local_tee{i}, rest, n, w, lb, vs, Con{w, us}, k, t, xs, {==}, tee(b, n, w, lb, us, k, C.As.code(rest, Nil{}), i, K.and.l(Nat.is_lt(U32.to_nat(i), k), As.seen(rest, n, k), hs), when.ok(Sd.Bool.is_eq(b, w), As.typed(rest, n, w, lb, Con{w, us}), t, e)),
        sound(rest, n, w, lb, Con{w, us}, k, t, K.and.r(Nat.is_lt(U32.to_nat(i), k), As.seen(rest, n, k), hs), when.r(Sd.Bool.is_eq(b, w), As.typed(rest, n, w, lb, Con{w, us}), t, e)))
    case Con{C.As.tee{+i}, +rest} Nil{}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.get{+i}, +rest} +us:
      step(Sx.Wasm.Instr.local_get{i}, rest, n, w, lb, us, Con{w, us}, k, t, xs, {==}, V.get(i, n, w, lb, us, k, C.As.code(rest, Nil{}), K.and.l(Nat.is_lt(U32.to_nat(i), k), As.seen(rest, n, k), hs)),
        sound(rest, n, w, lb, Con{w, us}, k, t, K.and.r(Nat.is_lt(U32.to_nat(i), k), As.seen(rest, n, k), hs), e))
    case Con{C.As.call{+f}, +rest} +us:
      -t16 = C.As.code(rest, Nil{})
      -t15 = Sound(Con{C.As.call{f}, rest}, n, w, lb, us, k, t)
      {\{Some: \{It.Ty: +p => +v => h3 => e3 => By.maybe.of(List<&2, Bool>, V.Pops(p, v, us), m2 => @e22: {Call.after(m2, v, r2 => As.typed(rest, n, w, lb, r2)) == Some{t} : Maybe<&2, Out>} -> t15, +hp => e22 => K.none.some(Out, t15, t, e22), +us2 => hp => e22 => (-t17 = V.go(t16, n, w, lb, V.St(w, Con{v, us2}, k)); step(Sx.Wasm.Instr.call{f}, rest, n, w, lb, us, Con{v, us2}, k, t, Con{C.As.call{f}, rest}, {==}, (%Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Vd.Wasm.valid.func(V.Cx(n, w, lb), f), V.Type.of(V.Cn.sig(n, f)), V.func(n, w, lb, f)) : {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(V.Cx(n, w, lb), _, V.St(w, us, k)), s => V.go(t16, n, w, lb, s)) == t17 : Maybe<&2, Vd.Wasm.Stack>}; %Equal.sym(Maybe<&2, It.Ty>, V.Cn.sig(n, f), Some{It.Ty{p, v}}, h3) : {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(V.Cx(n, w, lb), V.Type.of(_), V.St(w, us, k)), s => V.go(t16, n, w, lb, s)) == t17 : Maybe<&2, Vd.Wasm.Stack>}; Equal.cong(Maybe<&2, Vd.Wasm.Stack>, Maybe<&2, Vd.Wasm.Stack>, m => Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Maybe.map(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, b => Vd.Wasm.valid.pushes([It.Width.type(v)], b), m), s => V.go(t16, n, w, lb, s)), Vd.Wasm.valid.pops(V.Cx(n, w, lb), V.St(w, us, k), It.replicate.of2(p, v)), Some{V.St(w, us2, k)}, V.pops(n, w, lb, p, v, us, us2, V.Ls(w, k), hp))), sound(rest, n, w, lb, Con{v, us2}, k, t, hs, e22))))(e3); \{}}; \{None: h3 => e3 => K.none.some(Out, t15, t, e3); \{}}} : @s2: Maybe<&2, It.Ty> -> @+h3: {V.Cn.sig(n, f) == s2 : Maybe<&2, It.Ty>} -> @e3: {Call.typed(s2, us, r3 => As.typed(rest, n, w, lb, r3)) == Some{t} : Maybe<&2, Out>} -> t15}(V.Cn.sig(n, f), {==}, e)
    case Con{C.As.tail{+y, +f}, Nil{}} +us:
      tail(V.Cn.sig(n, f), y, n, w, lb, us, k, t, f, {==}, e)
    case Con{C.As.tail{+y, +f}, Con{+x, +rest}} +us:
      some.Sound(xs, n, w, lb, us, k, t, e)
    case Con{C.As.goto{+y}, Nil{}} Con{False{}, +us}:
      goto(V.Cn.type(n, y), n, w, lb, us, k, t, y, {==}, e)
    case Con{C.As.goto{+y}, Nil{}} Nil{}:
      K.none.some(Out, Sound([C.As.goto{y}], n, w, lb, vs, k, t), t, e)
    case Con{C.As.goto{+y}, Nil{}} Con{True{}, +us}:
      K.none.some(Out, Sound([C.As.goto{y}], n, w, lb, vs, k, t), t, e)
    case Con{C.As.goto{+y}, Con{+x, +rest}} +us:
      some.Sound(xs, n, w, lb, us, k, t, e)
    case Con{C.As.op{C.Op.return{}}, Nil{}} Con{+b, +us}:
      -t18 = C.Op.instr(C.Op.return{})
      stop(t18, n, w, lb, vs, k, t, [C.As.op{C.Op.return{}}], {==}, {\{True: \{True: g2 => V.ret(n, True{}, lb, us, k, Nil{}); \{False: g2 => K.ff({V.go([t18], n, False{}, lb, V.St(False{}, Con{True{}, us}, k)) == V.go(Nil{}, n, False{}, lb, V.Dead(False{}, k)) : Maybe<&2, Vd.Wasm.Stack>}, g2); \{}}}; \{False: \{False: g2 => V.ret(n, False{}, lb, us, k, Nil{}); \{True: g2 => K.ff({V.go([t18], n, True{}, lb, V.St(True{}, Con{False{}, us}, k)) == V.go(Nil{}, n, True{}, lb, V.Dead(True{}, k)) : Maybe<&2, Vd.Wasm.Stack>}, g2); \{}}}; \{}}} : @b2: Bool -> @w2: Bool -> @g2: K.Yes(Sd.Bool.is_eq(b2, w2)) -> {V.go([t18], n, w2, lb, V.St(w2, Con{b2, us}, k)) == V.go(Nil{}, n, w2, lb, V.Dead(w2, k)) : Maybe<&2, Vd.Wasm.Stack>}}(b, w, when.ok(Sd.Bool.is_eq(b, w), Some{Out.dead{}}, t, e)), when.r(Sd.Bool.is_eq(b, w), Some{Out.dead{}}, t, e))
    case Con{C.As.op{C.Op.return{}}, Nil{}} Nil{}:
      K.none.some(Out, Sound([C.As.op{C.Op.return{}}], n, w, lb, vs, k, t), t, e)
    case Con{C.As.op{C.Op.return{}}, Con{+x, +rest}} +us:
      some.Sound(xs, n, w, lb, us, k, t, e)
    case Con{C.As.op{C.Op.unreachable{}}, Nil{}} +us:
      stop(C.Op.instr(C.Op.unreachable{}), n, w, lb, us, k, t, [C.As.op{C.Op.unreachable{}}], {==}, V.unreachable(n, w, lb, us, k, Nil{}), e)
    case Con{C.As.op{C.Op.unreachable{}}, Con{+x, +rest}} +us:
      some.Sound(xs, n, w, lb, us, k, t, e)
    case Con{C.As.if{+a, +b}, +rest} Con{False{}, +us}:
      +t22 = As.seen(b, n, k)
      +t21 = As.typed(b, n, w, Con{[C.i64()], lb}, Nil{})
      +t20 = As.typed(a, n, w, Con{[C.i64()], lb}, Nil{})
      -t19 = As.seen(rest, n, k)
      +oa = Ends.one(t20, True{})
      +ob = Ends.one(t21, True{})
      +tr = As.typed(rest, n, w, lb, Con{True{}, us})
      +e2 = when.r(oa, when(ob, tr), t, e)
      +h2 = K.and.r(As.seen(a, n, k), Bool.and(t22, t19), hs)
      step(Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.value{C.i64()}, C.As.code(a, Nil{}), C.As.code(b, Nil{})}, rest, n, w, lb, vs, Con{True{}, us}, k, t, xs, {==},
        V.if(n, w, lb, us, k, C.As.code(rest, Nil{}), C.As.code(a, Nil{}), C.As.code(b, Nil{}),
          block.one(t20, a, n, w, lb, k, when.ok(oa, when(ob, tr), t, e), {==}, u => d => sound(a, n, w, Con{[C.i64()], lb}, Nil{}, k, u, K.and.l(As.seen(a, n, k), Bool.and(t22, t19), hs), d)),
          block.one(t21, b, n, w, lb, k, when.ok(ob, tr, t, e2), {==}, u => d => sound(b, n, w, Con{[C.i64()], lb}, Nil{}, k, u, K.and.l(t22, t19, h2), d))),
        sound(rest, n, w, lb, Con{True{}, us}, k, t, K.and.r(t22, t19, h2), when.r(ob, tr, t, e2)))
    case Con{C.As.if{+a, +b}, +rest} Nil{}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.if{+a, +b}, +rest} Con{True{}, +us}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.when{+a}, +rest} Con{False{}, +us}:
      +oa = Ends.none(As.typed(a, n, w, Con{Nil{}, lb}, Nil{}))
      +tr = As.typed(rest, n, w, lb, us)
      step(Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, C.As.code(a, Nil{}), Nil{}}, rest, n, w, lb, vs, us, k, t, xs, {==},
        V.when(n, w, lb, us, k, C.As.code(rest, Nil{}), C.As.code(a, Nil{}),
          block.none(As.typed(a, n, w, Con{Nil{}, lb}, Nil{}), a, n, w, lb, k, when.ok(oa, tr, t, e), {==}, u => d => sound(a, n, w, Con{Nil{}, lb}, Nil{}, k, u, K.and.l(As.seen(a, n, k), As.seen(rest, n, k), hs), d))),
        sound(rest, n, w, lb, us, k, t, K.and.r(As.seen(a, n, k), As.seen(rest, n, k), hs), when.r(oa, tr, t, e)))
    case Con{C.As.when{+a}, +rest} Nil{}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.when{+a}, +rest} Con{True{}, +us}:
      some.Sound(xs, n, w, lb, vs, k, t, e)
    case Con{C.As.loop{+a}, +rest} +us:
      +oa = Ends.one(As.typed(a, n, w, Con{Nil{}, lb}, Nil{}), True{})
      +tr = As.typed(rest, n, w, lb, Con{True{}, us})
      step(Sx.Wasm.Instr.loop{Sx.Wasm.Blocktype.value{C.i64()}, C.As.code(a, Nil{})}, rest, n, w, lb, us, Con{True{}, us}, k, t, xs, {==},
        V.loop(n, w, lb, us, k, C.As.code(rest, Nil{}), C.As.code(a, Nil{}),
          block.loop(As.typed(a, n, w, Con{Nil{}, lb}, Nil{}), a, n, w, lb, k, when.ok(oa, tr, t, e), {==}, u => d => sound(a, n, w, Con{Nil{}, lb}, Nil{}, k, u, K.and.l(As.seen(a, n, k), As.seen(rest, n, k), hs), d))),
        sound(rest, n, w, lb, Con{True{}, us}, k, t, K.and.r(As.seen(a, n, k), As.seen(rest, n, k), hs), when.r(oa, tr, t, e)))
    case Con{C.As.flo{+o, +i}, +rest} +us:
      flo(F32.Flo.is_two(o), w, us, o, i, n, lb, k, t, rest, {==}, K.and.l(Nat.is_lt(U32.to_nat(i), k), As.seen(rest, n, k), hs), e, r => d => sound(rest, n, w, lb, r, k, t, K.and.r(Nat.is_lt(U32.to_nat(i), k), As.seen(rest, n, k), hs), d))
    case Con{C.As.br{+d}, Nil{}} +us:
      -t23 = Sound([C.As.br{d}], n, w, lb, us, k, t)
      {\{Some: \{Nil: h4 => e4 => stop(Sx.Wasm.Instr.br{d}, n, w, lb, us, k, t, [C.As.br{d}], {==}, V.br(n, w, lb, us, k, Nil{}, d, h4), e4); \{Con: _ => _ => h4 => e4 => K.none.some(Out, t23, t, e4); \{}}}; \{None: h4 => e4 => K.none.some(Out, t23, t, e4); \{}}} : @m3: Maybe<&2, List<&2, Sx.Wasm.Valtype>> -> @h4: {Vd.Wasm.at(List<&2, Sx.Wasm.Valtype>, lb, d) == m3 : Maybe<&2, List<&2, Sx.Wasm.Valtype>>} -> @e4: {Br.typed(m3) == Some{t} : Maybe<&2, Out>} -> t23}(Vd.Wasm.at(List<&2, Sx.Wasm.Valtype>, lb, d), {==}, e)
    case Con{C.As.br{+d}, Con{+x, +rest}} +us:
      K.none.some(Out, Sound(Con{C.As.br{d}, Con{x, rest}}, n, w, lb, us, k, t), t, e)
