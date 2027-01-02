# SPIR-V Build: linear upper bound on the word length of Native functions
# =======================================================================
#
# Bounds Bodies.len(Ls.Funs.bodies(fs, Nil{})) by Funs.w(fs), a single-pass
# structural measure over Nt.Fun that never calls Cd.Ins.code. From it,
# rt.len.le proves that the runtime fits in 50000 words without triggering
# branch-continuation blowup in call-by-name checking.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../Native/impl.bend as Nt
import ../../../Runtime/impl.bend as Rt
import ../../Machine/impl.bend as Ma
import ../../Code/impl.bend as Cd
import ../../Link/spec.bend as Ls
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/lin.bend as L
import ../../Link/proofs/terms.bend as Te
import ./terms.bend as Te2

# Length of linked bodies
# -----------------------

def Bodies.len(bs: List<&2, Cd.Body>) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{Cd.Body{_, _, _, ws}, rest}:
      Nat.add(Te.length.of4(ws), Bodies.len(rest))

def Body.len(b: Cd.Body) -> Nat:
  match b:
    case Cd.Body{_, _, _, ws}:
      Te.length.of4(ws)

# Arithmetic helpers
# ------------------

def nat.rearr(+a: Nat, +b: Nat, +c: Nat, +d: Nat) ->
  {Nat.add(a, Nat.add(b, Nat.add(c, d))) == Nat.add(Nat.add(Nat.add(a, c), b), d) : Nat}:
  -t1 = Nat.add(a, Nat.add(b, Nat.add(c, d)))
  %Equal.sym(Nat, Nat.add(Nat.add(Nat.add(a, c), b), d), Nat.add(Nat.add(a, c), Nat.add(b, d)), K.add.assoc(Nat.add(a, c), b, d)) :
    {t1 == _ : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(a, c), Nat.add(b, d)), Nat.add(a, Nat.add(c, Nat.add(b, d))), K.add.assoc(a, c, Nat.add(b, d))) :
    {t1 == _ : Nat}
  %K.add.swap(c, b, d) : {t1 == Nat.add(a, _) : Nat}
  {==}

# Exact word count of instructions
# --------------------------------

def Ref.w(r: Cd.Ref) -> Nat:
  match r:
    case Cd.Ref.const{_, _}:
      2n
    case _:
      0n

def Yes.w(-x: Cd.Ref, -wx: Nat) -> Data:
  K.Yes(Nat.is_le(Ref.w(x), wx))


def add.w(x: Cd.Ref, y: Cd.Ref) -> Nat:
  Nat.add(4n, Nat.add(Ref.w(x), Ref.w(y)))


def add.of2(x: Cd.Ref) -> Nat:
  Nat.add(4n, Nat.add(Ref.w(x), 2n))


def Instr.w(i: Cd.Instr) -> Nat:
  match i:
    case Cd.Instr{_, x, y, _, _}:
      add.w(x, y)

def Instrs.w(xs: List<&2, Cd.Instr>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{i, rest}:
      Nat.add(Instr.w(i), Instrs.w(rest))

def Out.w(o: Cd.Out) -> Nat:
  match o:
    case Cd.Out{_, _, xs}:
      Instrs.w(xs)

def mode.words.len(r: Cd.Ref, +at: U32, +tail: List<&2, Cd.Word32>) ->
  {List.length(&2, Cd.Word32, Cd.Mode.words(Cd.Ref.mode(r, at), tail)) == Nat.add(Ref.w(r), Te.length.of4(tail)) : Nat}:
  match r:
    case Cd.Ref.local{_}:
      {==}
    case Cd.Ref.const{_, _}:
      {==}
    case Cd.Ref.cell{_, _}:
      {==}
    case Cd.Ref.reg{_}:
      {==}
    case Cd.Ref.any{}:
      {==}

def instrs.words.len(xs: List<&2, Cd.Instr>, +at: U32, +ks: List<&2, Cd.Word32>) ->
  {List.length(&2, Cd.Word32, Cd.Instrs.words(xs, at, ks)) == Nat.add(Instrs.w(xs), Te.length.of4(ks)) : Nat}:
  match xs:
    case Nil{}:
      %K.add.zero(Te.length.of4(ks)) : {List.length(&2, Cd.Word32, Te2.go.of2(ks, xs)) == _ : Nat}
      K.rev.len(Cd.Word32, ks, xs)
    case Con{Cd.Instr{+o, +x, +y, +e, +d}, +rest}:
      -t2 = Nat.add(Nat.add(Ref.w(x), Ref.w(y)), Te.length.of4(ks))
      +m = Cd.Ref.mode(x, at)
      +a2 = U32.add(at, Cd.Mode.size(m))
      +l = Cd.Ref.mode(y, a2)
      +at2 = Te2.sub.of2(a2, l)
      +ms = Te2.words.words(m, l)
      +ks2 = Te2.go.of2(ms, ks)
      +tail = Cd.Instrs.words(rest, at2, ks2)
      -t1 = List.length(&2, Cd.Word32, Cd.Modes.instr(m, l, Ma.Op.number(o), e, d, tail))
      +ems : {Te.length.of4(ms) == Nat.add(Ref.w(x), Ref.w(y)) : Nat} =
        %K.add.zero(Ref.w(y)) : {Te.length.of4(ms) == Nat.add(Ref.w(x), _) : Nat}
        %mode.words.len(y, a2, Nil{}) : {Te.length.of4(ms) == Nat.add(Ref.w(x), _) : Nat}
        mode.words.len(x, at, Cd.Mode.words(l, Nil{}))
      +eks2 : {Te.length.of4(ks2) == t2 : Nat} =
        %ems : {Te.length.of4(ks2) == Nat.add(_, Te.length.of4(ks)) : Nat}
        K.rev.len(Cd.Word32, ms, ks)
      +etail : {Te.length.of4(tail) == Nat.add(Instrs.w(rest), t2) : Nat} =
        %eks2 : {Te.length.of4(tail) == Nat.add(Instrs.w(rest), _) : Nat}
        instrs.words.len(rest, at2, ks2)
      %nat.rearr(4n, Instrs.w(rest), Nat.add(Ref.w(x), Ref.w(y)), Te.length.of4(ks)) : {t1 == _ : Nat}
      %etail : {t1 == Nat.add(4n, _) : Nat}
      {\{Cd.Mode: _ => _ => _ => _ => \{Cd.Mode: _ => _ => _ => _ => {==}; \{}}; \{}} : @m2: Cd.Mode -> @l2: Cd.Mode -> {List.length(&2, Cd.Word32, Cd.Modes.instr(m2, l2, Ma.Op.number(o), e, d, tail)) == Nat.add(4n, Te.length.of4(tail)) : Nat}}(m, l)

def out.body.len(o: Cd.Out, +g: Nt.Fn, +k: Nat) ->
  {Body.len(Cd.Out.body(o, g, k)) == 1n+Out.w(o) : Nat}:
  match o:
    case Cd.Out{+n, _, +xs}:
      -t1 = List.length(&2, Cd.Word32, Cd.Instrs.words(xs, U32.shln(n, 2n), Nil{}))
      %K.add.zero(Instrs.w(xs)) : {1n+t1 == 1n+_ : Nat}
      %instrs.words.len(xs, U32.shln(n, 2n), Nil{}) : {1n+t1 == 1n+_ : Nat}
      {==}

# Operand constant-word weight
# ----------------------------

def Exp.rw(e: Nt.Exp) -> Nat:
  match e:
    case Nt.Exp.imm{_}:
      2n
    case _:
      0n

def add.rw(x: Nt.Exp, y: Nt.Exp) -> Nat:
  Nat.add(4n, Nat.add(Exp.rw(x), Exp.rw(y)))


def ref.w.le(r: Cd.Ref) -> K.Yes(Nat.is_le(Ref.w(r), 2n)):
  match r:
    case Cd.Ref.local{_}:
      {==}
    case Cd.Ref.const{_, _}:
      {==}
    case Cd.Ref.cell{_, _}:
      {==}
    case Cd.Ref.reg{_}:
      {==}
    case Cd.Ref.any{}:
      {==}

def exp.ref.w(e: Nt.Exp, +ok: Bool, +t: Nat) ->
  K.Yes(Nat.is_le(Ref.w(Cd.Exp.ref(e, ok, t)), Exp.rw(e))):
  match e:
    case Nt.Exp.loc{_}:
      {==}
    case Nt.Exp.imm{+w}:
      ref.w.le(Cd.Wd.ref(w))
    case Nt.Exp.reg{_}:
      {==}
    case Nt.Exp.load{x, +i}:
      %Equal.sym(Nat, Ref.w(Maybe.default(&2, Cd.Ref, Cd.Load.ref(ok && Nat.is_lt(i, 1000n), x, i), Cd.Ref.local{t})), 0n,
        {\{True: \{Nt.Exp.loc: _ => {==}; \{Nt.Exp.imm: _ => {==}; \{Nt.Exp.reg: _ => {==}; \{Nt.Exp.load: _ => _ => {==}; \{Nt.Exp.field: _ => _ => _ => {==}; \{Nt.Exp.byte: _ => _ => {==}; \{Nt.Exp.op: _ => _ => _ => {==}; \{Nt.Exp.if: _ => _ => _ => _ => _ => {==}; \{}}}}}}}}}; \{False: _ => {==}; \{}}} : @b2: Bool -> @x2: Nt.Exp -> {Ref.w(Maybe.default(&2, Cd.Ref, Cd.Load.ref(b2, x2, i), Cd.Ref.local{t})) == 0n : Nat}}(ok && Nat.is_lt(i, 1000n), x)) :
        K.Yes(Nat.is_le(_, 0n))
      {==}
    case Nt.Exp.field{_, _, _}:
      {==}
    case Nt.Exp.byte{_, _}:
      {==}
    case Nt.Exp.op{_, _, _}:
      {==}
    case Nt.Exp.if{_, _, _, _, _}:
      {==}

# Single-instruction bounds
# -------------------------

def out.uses.w(o: Cd.Out, +i: Nat) -> {Out.w(Cd.Out.uses(o, i)) == Out.w(o) : Nat}:
  match o:
    case Cd.Out{_, _, _}:
      {==}

def out.ins.w(o: Cd.Out, +i: Cd.Instr) -> {Out.w(Cd.Out.ins(o, i)) == Nat.add(Instr.w(i), Out.w(o)) : Nat}:
  match o:
    case Cd.Out{_, _, _}:
      {==}

def ins.le.xy(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +wx: Nat, +wy: Nat, +e: U32, +d: Cd.Word32, +r: Cd.Out,
  hx: Yes.w(x, wx), hy: Yes.w(y, wy)) ->
  K.Yes(Nat.is_le(Out.w(Cd.Out.ins(r, Cd.Instr{o, x, y, e, d})), Nat.add(Nat.add(4n, Nat.add(wx, wy)), Out.w(r)))):
  +i : Cd.Instr = Cd.Instr{o, x, y, e, d}
  %Equal.sym(Nat, Out.w(Cd.Out.ins(r, i)), Nat.add(Instr.w(i), Out.w(r)), out.ins.w(r, i)) :
    K.Yes(Nat.is_le(_, Nat.add(Nat.add(4n, Nat.add(wx, wy)), Out.w(r))))
  K.le.add.r(Instr.w(i), Nat.add(4n, Nat.add(wx, wy)), Out.w(r), K.le.mono(4n, Nat.add(Ref.w(x), Ref.w(y)), Nat.add(wx, wy), K.both.le(Ref.w(x), Ref.w(y), wx, wy, hx, hy)))

def ins.le.x(+o: Ma.Op, +x: Cd.Ref, +wx: Nat, +e: U32, +d: Cd.Word32, +r: Cd.Out,
  hx: Yes.w(x, wx)) ->
  K.Yes(Nat.is_le(Out.w(Cd.Out.ins(r, Cd.Instr{o, x, Cd.Ref.any{}, e, d})), Nat.add(Nat.add(4n, wx), Out.w(r)))):
  +i : Cd.Instr = Cd.Instr{o, x, Cd.Ref.any{}, e, d}
  %Equal.sym(Nat, Out.w(Cd.Out.ins(r, i)), Nat.add(Instr.w(i), Out.w(r)), out.ins.w(r, i)) :
    K.Yes(Nat.is_le(_, Nat.add(Nat.add(4n, wx), Out.w(r))))
  K.le.add.r(Instr.w(i), Nat.add(4n, wx), Out.w(r), K.le.mono(4n, Nat.add(Ref.w(x), 0n), wx,
      (%Equal.sym(Nat, Nat.add(Ref.w(x), 0n), Ref.w(x), K.add.zero(Ref.w(x))) : K.Yes(Nat.is_le(_, wx)); hx)))

def ins.le.loc.y(+o: Ma.Op, +j: Nat, +y: Cd.Ref, +wy: Nat, +e: U32, +d: Cd.Word32, +r: Cd.Out,
  hy: Yes.w(y, wy)) ->
  K.Yes(Nat.is_le(Out.w(Cd.Out.ins(r, Cd.Instr{o, Cd.Ref.local{j}, y, e, d})), Nat.add(Nat.add(4n, wy), Out.w(r)))):
  +i : Cd.Instr = Cd.Instr{o, Cd.Ref.local{j}, y, e, d}
  %Equal.sym(Nat, Out.w(Cd.Out.ins(r, i)), Nat.add(Instr.w(i), Out.w(r)), out.ins.w(r, i)) :
    K.Yes(Nat.is_le(_, Nat.add(Nat.add(4n, wy), Out.w(r))))
  K.le.add.r(Instr.w(i), Nat.add(4n, wy), Out.w(r), K.le.mono(4n, Ref.w(y), wy, hy))

def ins.le.xc(+o: Ma.Op, +x: Cd.Ref, +wx: Nat, +lo: Cd.Word32, +hi: Cd.Word32, +e: U32, +d: Cd.Word32, +r: Cd.Out,
  hx: Yes.w(x, wx)) ->
  K.Yes(Nat.is_le(Out.w(Cd.Out.ins(r, Cd.Instr{o, x, Cd.Ref.const{lo, hi}, e, d})), Nat.add(Nat.add(6n, wx), Out.w(r)))):
  +i : Cd.Instr = Cd.Instr{o, x, Cd.Ref.const{lo, hi}, e, d}
  %Equal.sym(Nat, Out.w(Cd.Out.ins(r, i)), Nat.add(Instr.w(i), Out.w(r)), out.ins.w(r, i)) :
    K.Yes(Nat.is_le(_, Nat.add(Nat.add(6n, wx), Out.w(r))))
  %K.add.comm(wx, 2n) : K.Yes(Nat.is_le(Nat.add(Instr.w(i), Out.w(r)), Nat.add(Nat.add(4n, _), Out.w(r))))
  K.le.add.r(Instr.w(i), Nat.add(4n, Nat.add(wx, 2n)), Out.w(r), K.le.mono(4n, Nat.add(Ref.w(x), 2n), Nat.add(wx, 2n), K.le.add.r(Ref.w(x), wx, 2n, hx)))

def ins.le4(+o: Ma.Op, +e: U32, +d: Cd.Word32, +r: Cd.Out) ->
  K.Yes(Nat.is_le(Out.w(Cd.Out.ins(r, Cd.Instr{o, Cd.Ref.any{}, Cd.Ref.any{}, e, d})), Nat.add(4n, Out.w(r)))):
  +i : Cd.Instr = Cd.Instr{o, Cd.Ref.any{}, Cd.Ref.any{}, e, d}
  %Equal.sym(Nat, Out.w(Cd.Out.ins(r, i)), Nat.add(4n, Out.w(r)), out.ins.w(r, i)) :
    K.Yes(Nat.is_le(_, Nat.add(4n, Out.w(r))))
  K.le.refl(Nat.add(4n, Out.w(r)))

def give.le.xy(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +wx: Nat, +wy: Nat, +d: Nat, +r: Cd.Out,
  hx: Yes.w(x, wx), hy: Yes.w(y, wy)) ->
  K.Yes(Nat.is_le(Out.w(Cd.Give(o, x, y, d, r)), Nat.add(Nat.add(4n, Nat.add(wx, wy)), Out.w(r)))):
  %Equal.sym(Nat, Out.w(Cd.Give(o, x, y, d, r)), Out.w(Cd.Put(o, x, y, d, r)), out.uses.w(Cd.Put(o, x, y, d, r), d)) :
    K.Yes(Nat.is_le(_, Nat.add(Nat.add(4n, Nat.add(wx, wy)), Out.w(r))))
  ins.le.xy(o, x, y, wx, wy, 0, Cd.Word32.k{U32.from_nat(d)}, r, hx, hy)

def give.le.x(+o: Ma.Op, +x: Cd.Ref, +wx: Nat, +d: Nat, +r: Cd.Out,
  hx: Yes.w(x, wx)) ->
  K.Yes(Nat.is_le(Out.w(Cd.Give(o, x, Cd.Ref.any{}, d, r)), Nat.add(Nat.add(4n, wx), Out.w(r)))):
  %Equal.sym(Nat, Out.w(Cd.Give(o, x, Cd.Ref.any{}, d, r)), Out.w(Cd.Put(o, x, Cd.Ref.any{}, d, r)), out.uses.w(Cd.Put(o, x, Cd.Ref.any{}, d, r), d)) :
    K.Yes(Nat.is_le(_, Nat.add(Nat.add(4n, wx), Out.w(r))))
  ins.le.x(o, x, wx, 0, Cd.Word32.k{U32.from_nat(d)}, r, hx)

def give.le.xc(+o: Ma.Op, +x: Cd.Ref, +wx: Nat, +lo: Cd.Word32, +hi: Cd.Word32, +d: Nat, +r: Cd.Out,
  hx: Yes.w(x, wx)) ->
  K.Yes(Nat.is_le(Out.w(Cd.Give(o, x, Cd.Ref.const{lo, hi}, d, r)), Nat.add(Nat.add(6n, wx), Out.w(r)))):
  +t1 = Cd.Put(o, x, Cd.Ref.const{lo, hi}, d, r)
  %Equal.sym(Nat, Out.w(Cd.Give(o, x, Cd.Ref.const{lo, hi}, d, r)), Out.w(t1), out.uses.w(t1, d)) :
    K.Yes(Nat.is_le(_, Nat.add(Nat.add(6n, wx), Out.w(r))))
  ins.le.xc(o, x, wx, lo, hi, 0, Cd.Word32.k{U32.from_nat(d)}, r, hx)

def go.le4(+k: U32, +r: Cd.Out) ->
  K.Yes(Nat.is_le(Out.w(Cd.Go(k, r)), Nat.add(4n, Out.w(r)))):
  ins.le4(Ma.Op.go{}, 0, Cd.Far(k, r), r)

# Tests, Ops, Fields, Grow
# ------------------------

def Steps.w(ss: List<&2, Cd.Step>) -> Nat:
  match ss:
    case Nil{}:
      0n
    case Con{Cd.Step.need{_, x, y}, rest}:
      Nat.add(add.w(x, y), Steps.w(rest))
    case Con{Cd.Step.hit{_, x, y}, rest}:
      Nat.add(add.w(x, y), Steps.w(rest))

def steps.put.w(ss: List<&2, Cd.Step>, +h: U32, +k: U32, +r: Cd.Out) ->
  {Out.w(Cd.Steps.put(ss, h, k, r)) == Nat.add(Steps.w(ss), Out.w(r)) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{Cd.Step.need{+o, +x, +y}, +rest}:
      +p = Cd.Steps.put(rest, h, k, r)
      +i : Cd.Instr = Cd.Instr{o, x, y, 0, Cd.Far(k, p)}
      %Equal.sym(Nat, Nat.add(Nat.add(Instr.w(i), Steps.w(rest)), Out.w(r)), Nat.add(Instr.w(i), Nat.add(Steps.w(rest), Out.w(r))), K.add.assoc(Instr.w(i), Steps.w(rest), Out.w(r))) : {Out.w(Cd.Out.ins(p, i)) == _ : Nat}
      %steps.put.w(rest, h, k, r) : {Out.w(Cd.Out.ins(p, i)) == Nat.add(Instr.w(i), _) : Nat}
      out.ins.w(p, i)
    case Con{Cd.Step.hit{+o, +x, +y}, +rest}:
      +p = Cd.Steps.put(rest, h, k, r)
      +i : Cd.Instr = Cd.Instr{Ma.Op.no{o}, x, y, 0, Cd.Far(h, p)}
      %Equal.sym(Nat, Nat.add(Nat.add(Instr.w(i), Steps.w(rest)), Out.w(r)), Nat.add(Instr.w(i), Nat.add(Steps.w(rest), Out.w(r))), K.add.assoc(Instr.w(i), Steps.w(rest), Out.w(r))) : {Out.w(Cd.Out.ins(p, i)) == _ : Nat}
      %steps.put.w(rest, h, k, r) : {Out.w(Cd.Out.ins(p, i)) == Nat.add(Instr.w(i), _) : Nat}
      out.ins.w(p, i)

def Test.w(o: Nt.Test, +wx: Nat, +wy: Nat) -> Nat:
  match o:
    case Nt.Test.eq{}:
      Nat.add(4n, Nat.add(wx, wy))
    case Nt.Test.lt{}:
      Nat.add(4n, Nat.add(wx, wy))
    case Nt.Test.same{}:
      Nat.add(4n, Nat.add(wx, wy))
    case Nt.Test.ctor{k}:
      Bool.pick(Nat, Cd.Special.is_none(Nt.Special.of(k)), Nat.add(6n, wx), Nat.add(12n, Nat.add(wx, wx)))
    case Nt.Test.count{k, _}:
      Bool.pick(Nat, Cd.Special.is_none(Nt.Special.of(k)), Nat.add(6n, wx), Nat.add(12n, Nat.add(wx, wx)))
    case Nt.Test.exact{k, _}:
      Bool.pick(Nat, Cd.Special.is_none(Nt.Special.of(k)), Nat.add(6n, wx), Nat.add(12n, Nat.add(wx, wx)))
    case Nt.Test.bits{}:
      Nat.add(Nat.add(6n, wx), Nat.add(6n, wy))
    case Nt.Test.rel{Nt.Rel.bit{}}:
      Nat.add(6n, wx)
    case Nt.Test.rel{_}:
      Nat.add(4n, Nat.add(wx, wy))
    case _:
      Nat.add(6n, wx)

def step.w.xc(+x: Cd.Ref, +wx: Nat, hx: Yes.w(x, wx)) ->
  K.Yes(Nat.is_le(Nat.add(add.of2(x), 0n), Nat.add(6n, wx))):
  %Equal.sym(Nat, Nat.add(add.of2(x), 0n), add.of2(x), K.add.zero(add.of2(x))) :
    K.Yes(Nat.is_le(_, Nat.add(6n, wx)))
  %K.add.comm(wx, 2n) : K.Yes(Nat.is_le(add.of2(x), Nat.add(4n, _)))
  K.le.mono(4n, Nat.add(Ref.w(x), 2n), Nat.add(wx, 2n), K.le.add.r(Ref.w(x), wx, 2n, hx))

def step.w.xc2(+x: Cd.Ref, +wx: Nat, +hx: Yes.w(x, wx)) ->
  K.Yes(Nat.is_le(Nat.add(add.of2(x), Nat.add(add.of2(x), 0n)), Nat.add(12n, Nat.add(wx, wx)))):
  -t3 = Nat.add(wx, wx)
  -t2 = Nat.add(Nat.add(6n, wx), Nat.add(6n, wx))
  -t1 = Nat.add(6n, Nat.add(wx, Nat.add(6n, wx)))
  +s1 = add.of2(x)
  +s2 = Nat.add(s1, 0n)
  +h1 : K.Yes(Nat.is_le(s1, Nat.add(6n, wx))) =
    (%K.add.comm(wx, 2n) : K.Yes(Nat.is_le(s1, Nat.add(4n, _)));
      K.le.mono(4n, Nat.add(Ref.w(x), 2n), Nat.add(wx, 2n), K.le.add.r(Ref.w(x), wx, 2n, hx)))
  +h2 : K.Yes(Nat.is_le(s2, Nat.add(6n, wx))) = step.w.xc(x, wx, hx)
  +hsum : K.Yes(Nat.is_le(Nat.add(s1, s2), t2)) =
    K.both.le(s1, s2, Nat.add(6n, wx), Nat.add(6n, wx), h1, h2)
  %Equal.trans(Nat, t2, t1, Nat.add(12n, t3),
      K.add.assoc(6n, wx, Nat.add(6n, wx)),
      (%Equal.sym(Nat, Nat.add(12n, t3), Nat.add(6n, Nat.add(6n, t3)), K.add.assoc(6n, 6n, t3)) : {t1 == _ : Nat}; %K.add.swap(6n, wx, wx) : {t1 == Nat.add(6n, _) : Nat}; {==})) :
    K.Yes(Nat.is_le(Nat.add(s1, s2), _))
  hsum

def pick.steps.w(b: Bool, +s1: Cd.Step, +s2: Cd.Step, +w: Nat,
  h1: {Steps.w([s1]) == w : Nat}, h2: {Steps.w([s2]) == w : Nat}) ->
  {Steps.w(Bool.pick(List<&2, Cd.Step>, b, [s1], [s2])) == w : Nat}:
  match b:
    case True{}:
      h1
    case False{}:
      h2

def count.is.w(n: Nat, +x: Cd.Ref) ->
  {Steps.w(Cd.Count.is(n, x)) == Nat.add(add.of2(x), 0n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      pick.steps.w(Nat.is_lt(p, 15n),
        Te.need.Const(x, p),
        Cd.Step.need{Ma.Op.lt{}, x, Cd.Zero()},
        Nat.add(add.of2(x), 0n), {==}, {==})

def cell.is.w(n: Nat, +k: List<&2, Word(8n)>, +x: Cd.Ref) ->
  {Steps.w(Cd.Cell.is(n, k, x)) == Nat.add(add.of2(x), 0n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      pick.steps.w(Nat.is_lt(p, 15n),
        Te.need.high(x, k, p),
        Cd.Step.need{Ma.Op.lt{}, x, Cd.Zero()},
        Nat.add(add.of2(x), 0n), {==}, {==})

def fields.is.w.one(+s: Nt.Special, +n: Nat, +x: Cd.Ref, +wx: Nat,
  +hx: Yes.w(x, wx)) ->
  K.Yes(Nat.is_le(Steps.w(Con{Bool.pick(Cd.Step, Te2.is_eq.of2(s, n), Te2.hit.kind(x), Te2.need.no(x)), Cd.Count.is(n, x)}),
    Nat.add(12n, Nat.add(wx, wx)))):
  -t1 = Cd.Count.is(n, x)
  %Equal.sym(Nat,
    Steps.w(Con{Bool.pick(Cd.Step, Te2.is_eq.of2(s, n), Te2.hit.kind(x), Te2.need.no(x)), t1}),
    Nat.add(add.of2(x), Steps.w(t1)),
    By.bool(Te2.is_eq.of2(s, n), b => {Steps.w(Con{Bool.pick(Cd.Step, b, Te2.hit.kind(x), Te2.need.no(x)), t1}) == Nat.add(add.of2(x), Steps.w(t1)) : Nat}, {==}, {==})) :
    K.Yes(Nat.is_le(_, Nat.add(12n, Nat.add(wx, wx))))
  %Equal.sym(Nat, Steps.w(t1), Nat.add(add.of2(x), 0n), count.is.w(n, x)) :
    K.Yes(Nat.is_le(Nat.add(add.of2(x), _), Nat.add(12n, Nat.add(wx, wx))))
  step.w.xc2(x, wx, hx)

def test.put.le(+o: Nt.Test, +x: Cd.Ref, +y: Cd.Ref, +wx: Nat, +wy: Nat, +h: U32, +k: U32, +r: Cd.Out,
  +hx: Yes.w(x, wx), +hy: Yes.w(y, wy)) ->
  K.Yes(Nat.is_le(Out.w(Cd.Steps.put(Cd.Test.steps(o, x, y), h, k, r)), Nat.add(Test.w(o, wx, wy), Out.w(r)))):
  +t8 = K.le.trans(Nat.add(add.of2(x), 0n), Nat.add(6n, wx), Nat.add(12n, Nat.add(wx, wx)), step.w.xc(x, wx, hx), K.both.le(6n, wx, 12n, Nat.add(wx, wx), {==}, K.le.add(wx, wx)))
  +t7 = {(%Equal.sym(Nat, Nat.add(add.w(x, y), 0n), add.w(x, y), K.add.zero(add.w(x, y))) : K.Yes(Nat.is_le(_, Nat.add(4n, Nat.add(wx, wy)))); K.le.mono(4n, Nat.add(Ref.w(x), Ref.w(y)), Nat.add(wx, wy), K.both.le(Ref.w(x), Ref.w(y), wx, wy, hx, hy))) : K.Yes(Nat.is_le(Nat.add(add.w(x, y), 0n), Nat.add(4n, Nat.add(wx, wy))))}
  +t6 = step.w.xc2(x, wx, hx)
  -t3 = Nat.add(add.of2(x), 0n)
  -t2 = Nat.add(12n, Nat.add(wx, wx))
  +t1 = step.w.xc(x, wx, hx)
  +ss = Cd.Test.steps(o, x, y)
  %Equal.sym(Nat, Out.w(Cd.Steps.put(ss, h, k, r)), Nat.add(Steps.w(ss), Out.w(r)), steps.put.w(ss, h, k, r)) :
    K.Yes(Nat.is_le(_, Nat.add(Test.w(o, wx, wy), Out.w(r))))
  K.le.add.r(Steps.w(ss), Test.w(o, wx, wy), Out.w(r), {\{Nt.Test.eq: t7; \{Nt.Test.lt: t7; \{Nt.Test.is_ctor: t1; \{Nt.Test.ctor: +k2 => {\{Nt.Special.none: t1; \{Nt.Special.zero: t6; \{Nt.Special.succ: t6; \{Nt.Special.wnil: t6; \{Nt.Special.wcon: t6; \{Nt.Special.u32: t6; \{}}}}}}} : @s2: Nt.Special -> K.Yes(Nat.is_le(Steps.w(Cd.Steps.join(Cd.Special.is(s2, x), [Te.need.kind(x, k2)])), Bool.pick(Nat, Cd.Special.is_none(s2), Nat.add(6n, wx), t2)))}(Nt.Special.of(k2)); \{Nt.Test.count: k2 => +n => {\{Nt.Special.none: (%Equal.sym(Nat, Steps.w(Cd.Count.is(n, x)), t3, count.is.w(n, x)) : K.Yes(Nat.is_le(_, Nat.add(6n, wx))); t1); \{Nt.Special.zero: fields.is.w.one(Nt.Special.zero{}, n, x, wx, hx); \{Nt.Special.succ: fields.is.w.one(Nt.Special.succ{}, n, x, wx, hx); \{Nt.Special.wnil: fields.is.w.one(Nt.Special.wnil{}, n, x, wx, hx); \{Nt.Special.wcon: fields.is.w.one(Nt.Special.wcon{}, n, x, wx, hx); \{Nt.Special.u32: fields.is.w.one(Nt.Special.u32{}, n, x, wx, hx); \{}}}}}}} : @s3: Nt.Special -> K.Yes(Nat.is_le(Steps.w(Cd.Fields.is(s3, n, x)), Bool.pick(Nat, Cd.Special.is_none(s3), Nat.add(6n, wx), t2)))}(Nt.Special.of(k2)); \{Nt.Test.exact: +k2 => +n => (+t5 = cell.is.w(n, k2, x); (-t4 = Cd.Cell.is(n, k2, x); {\{Nt.Special.none: \{True: (%Equal.sym(Nat, Steps.w(t4), t3, t5) : K.Yes(Nat.is_le(_, Nat.add(6n, wx))); t1); \{False: (%Equal.sym(Nat, Steps.w(t4), t3, t5) : K.Yes(Nat.is_le(_, Nat.add(6n, wx))); t1); \{}}}; \{Nt.Special.zero: \{True: (%Equal.sym(Nat, Steps.w(t4), t3, t5) : K.Yes(Nat.is_le(Nat.add(add.of2(x), _), t2)); t6); \{False: (%Equal.sym(Nat, Steps.w(t4), t3, t5) : K.Yes(Nat.is_le(_, t2)); t8); \{}}}; \{Nt.Special.succ: \{True: (%Equal.sym(Nat, Steps.w(t4), t3, t5) : K.Yes(Nat.is_le(Nat.add(add.of2(x), _), t2)); t6); \{False: (%Equal.sym(Nat, Steps.w(t4), t3, t5) : K.Yes(Nat.is_le(_, t2)); t8); \{}}}; \{Nt.Special.wnil: \{True: (%Equal.sym(Nat, Steps.w(t4), t3, t5) : K.Yes(Nat.is_le(Nat.add(add.of2(x), _), t2)); t6); \{False: (%Equal.sym(Nat, Steps.w(t4), t3, t5) : K.Yes(Nat.is_le(_, t2)); t8); \{}}}; \{Nt.Special.wcon: \{True: (%Equal.sym(Nat, Steps.w(t4), t3, t5) : K.Yes(Nat.is_le(Nat.add(add.of2(x), _), t2)); t6); \{False: (%Equal.sym(Nat, Steps.w(t4), t3, t5) : K.Yes(Nat.is_le(_, t2)); t8); \{}}}; \{Nt.Special.u32: \{True: (%Equal.sym(Nat, Steps.w(t4), t3, t5) : K.Yes(Nat.is_le(Nat.add(add.of2(x), _), t2)); t6); \{False: (%Equal.sym(Nat, Steps.w(t4), t3, t5) : K.Yes(Nat.is_le(_, t2)); t8); \{}}}; \{}}}}}}} : @s4: Nt.Special -> @b2: Bool -> K.Yes(Nat.is_le(Steps.w(Cd.Steps.join(Bool.pick(List<&2, Cd.Step>, b2, Cd.Special.is(s4, x), Nil{}), t4)), Bool.pick(Nat, Cd.Special.is_none(s4), Nat.add(6n, wx), t2)))}(Nt.Special.of(k2), Te.is_eq.of(k2, n)))); \{Nt.Test.is_pair: t1; \{Nt.Test.pair: _ => t1; \{Nt.Test.live: t1; \{Nt.Test.fun: t1; \{Nt.Test.exp: t1; \{Nt.Test.is_lab: t1; \{Nt.Test.lab: _ => t1; \{Nt.Test.same: t7; \{Nt.Test.rfl: t1; \{Nt.Test.nil: t1; \{Nt.Test.con: t1; \{Nt.Test.none: t1; \{Nt.Test.small: t1; \{Nt.Test.bits: (+sx = add.of2(x); +sy = Nat.add(add.of2(y), 0n); +h1 : K.Yes(Nat.is_le(sx, Nat.add(6n, wx))) = (%K.add.comm(wx, 2n) : K.Yes(Nat.is_le(sx, Nat.add(4n, _))); K.le.mono(4n, Nat.add(Ref.w(x), 2n), Nat.add(wx, 2n), K.le.add.r(Ref.w(x), wx, 2n, hx))); K.both.le(sx, sy, Nat.add(6n, wx), Nat.add(6n, wy), h1, step.w.xc(y, wy, hy))); \{Nt.Test.num: _ => t1; \{Nt.Test.rel: \{Nt.Rel.eq: t7; \{Nt.Rel.lt: t7; \{Nt.Rel.bit: t1; \{}}}}; \{Nt.Test.ptr: t1; \{Nt.Test.data: t1; \{Nt.Test.fwd: t1; \{Nt.Test.arr: t1; \{Nt.Test.unique: t1; \{}}}}}}}}}}}}}}}}}}}}}}}}}}}} : @o2: Nt.Test -> K.Yes(Nat.is_le(Steps.w(Cd.Test.steps(o2, x, y)), Test.w(o2, wx, wy)))}(o))

def Calc.w(c: Cd.Calc) -> Nat:
  match c:
    case Cd.Calc{_, x, y}:
      add.w(x, y)
    case Cd.Calc.two{_, x, y, _, z}:
      Nat.add(add.w(x, y), Nat.add(4n, Ref.w(z)))

def calc.put.w(c: Cd.Calc, +d: Nat, +r: Cd.Out) ->
  {Out.w(Cd.Calc.put(c, d, r)) == Nat.add(Calc.w(c), Out.w(r)) : Nat}:
  match c:
    case Cd.Calc{+o, +x, +y}:
      +p = Cd.Put(o, x, y, d, r)
      %out.ins.w(r, Te2.Instr.k(o, x, y, d)) : {Out.w(Cd.Out.uses(p, d)) == _ : Nat}
      out.uses.w(p, d)
    case Cd.Calc.two{+o, +x, +y, +p, +z}:
      +g2 = Cd.Give(p, Cd.Ref.local{d}, z, d, r)
      +p2 = Cd.Put(p, Cd.Ref.local{d}, z, d, r)
      +eg2 : {Out.w(g2) == Nat.add(Nat.add(4n, Ref.w(z)), Out.w(r)) : Nat} =
        %out.ins.w(r, Cd.Instr{p, Cd.Ref.local{d}, z, 0, Cd.Word32.k{U32.from_nat(d)}}) : {Out.w(Cd.Out.uses(p2, d)) == _ : Nat}
        out.uses.w(p2, d)
      +p1 = Cd.Put(o, x, y, d, g2)
      +w1 = add.w(x, y)
      +w2 = Nat.add(4n, Ref.w(z))
      %Equal.sym(Nat, Nat.add(Nat.add(w1, w2), Out.w(r)), Nat.add(w1, Nat.add(w2, Out.w(r))), K.add.assoc(w1, w2, Out.w(r))) : {Out.w(Cd.Out.uses(p1, d)) == _ : Nat}
      %eg2 : {Out.w(Cd.Out.uses(p1, d)) == Nat.add(w1, _) : Nat}
      %out.ins.w(g2, Te2.Instr.k(o, x, y, d)) : {Out.w(Cd.Out.uses(p1, d)) == _ : Nat}
      out.uses.w(p1, d)

def Prim.w(p: Nt.Prim, +wx: Nat, +wy: Nat) -> Nat:
  match p:
    case Nt.Prim.nat_double{}: Nat.add(4n, Nat.add(wx, wx))
    case Nt.Prim.nat_pred{}: Nat.add(6n, wx)
    case Nt.Prim.u32_not{}: Nat.add(6n, wx)
    case Nt.Prim.u32_inc{}: Nat.add(6n, wx)
    case Nt.Prim.u32_shl{}: Nat.add(6n, wx)
    case Nt.Prim.u32_shr{}: Nat.add(6n, wx)
    case Nt.Prim.u32_to_nat{}: Nat.add(6n, wx)
    case Nt.Prim.u32_count{_}: Nat.add(6n, wx)
    case Nt.Prim.u32_from_nat{}: Nat.add(6n, wx)
    case Nt.Prim.u32_fit{_}: Nat.add(12n, wx)
    case Nt.Prim.word_u32{_}: Nat.add(6n, wx)
    case Nt.Prim.word_nat{_}: Nat.add(6n, wx)
    case Nt.Prim.u32_word{}: Nat.add(6n, wx)
    case Nt.Prim.word_tail{_}: Nat.add(6n, wx)
    case _: Nat.add(4n, Nat.add(wx, wy))

def Op.w(o: Nt.Op, +wx: Nat, +wy: Nat) -> Nat:
  match o:
    case Nt.Op.q1{}: Nat.add(6n, wx)
    case Nt.Op.succ{}: Nat.add(6n, wx)
    case Nt.Op.to_u32{}: Nat.add(6n, wx)
    case Nt.Op.label{}: Nat.add(4n, wx)
    case Nt.Op.odd{}: Nat.add(4n, wx)
    case Nt.Op.data{}: Nat.add(6n, wx)
    case Nt.Op.prim{p}: Prim.w(p, wx, wy)
    case Nt.Op.adr{}: Nat.add(6n, wx)
    case Nt.Op.fwd{}: Nat.add(6n, wx)
    case Nt.Op.half{}: Nat.add(6n, wx)
    case Nt.Op.words{}: Nat.add(4n, wx)
    case Nt.Op.left{}: Nat.add(4n, wx)
    case Nt.Op.right{}: Nat.add(4n, wx)
    case Nt.Op.from{}: Nat.add(4n, wx)
    case Nt.Op.count{}: Nat.add(4n, wx)
    case Nt.Op.num{}: Nat.add(6n, wx)
    case Nt.Op.u32_of_num{}: Nat.add(6n, wx)
    case Nt.Op.share{}: Nat.add(6n, wx)
    case Nt.Op.fresh{}: Nat.add(6n, wx)
    case _: Nat.add(4n, Nat.add(wx, wy))

def cw.xy(+x: Cd.Ref, +y: Cd.Ref, +wx: Nat, +wy: Nat,
  hx: Yes.w(x, wx), hy: Yes.w(y, wy)) ->
  K.Yes(Nat.is_le(add.w(x, y), Nat.add(4n, Nat.add(wx, wy)))):
  K.le.mono(4n, Nat.add(Ref.w(x), Ref.w(y)), Nat.add(wx, wy), K.both.le(Ref.w(x), Ref.w(y), wx, wy, hx, hy))

def cw.xc(+x: Cd.Ref, +wx: Nat, hx: Yes.w(x, wx)) ->
  K.Yes(Nat.is_le(add.of2(x), Nat.add(6n, wx))):
  %K.add.comm(wx, 2n) : K.Yes(Nat.is_le(add.of2(x), Nat.add(4n, _)))
  K.le.mono(4n, Nat.add(Ref.w(x), 2n), Nat.add(wx, 2n), K.le.add.r(Ref.w(x), wx, 2n, hx))

def cw.xa(+x: Cd.Ref, +wx: Nat, hx: Yes.w(x, wx)) ->
  K.Yes(Nat.is_le(Nat.add(4n, Nat.add(Ref.w(x), 0n)), Nat.add(4n, wx))):
  %Equal.sym(Nat, Nat.add(Ref.w(x), 0n), Ref.w(x), K.add.zero(Ref.w(x))) : K.Yes(Nat.is_le(Nat.add(4n, _), Nat.add(4n, wx)))
  K.le.mono(4n, Ref.w(x), wx, hx)

def op.calc.le(+o: Nt.Op, +x: Cd.Ref, +y: Cd.Ref, +wx: Nat, +wy: Nat, +d: Nat, +r: Cd.Out,
  +hx: Yes.w(x, wx), +hy: Yes.w(y, wy)) ->
  K.Yes(Nat.is_le(Out.w(Cd.Calc.put(Cd.Op.calc(o, x, y), d, r)), Nat.add(Op.w(o, wx, wy), Out.w(r)))):
  +t3 = cw.xa(x, wx, hx)
  +t2 = cw.xc(x, wx, hx)
  +t1 = cw.xy(x, y, wx, wy, hx, hy)
  +c = Cd.Op.calc(o, x, y)
  %Equal.sym(Nat, Out.w(Cd.Calc.put(c, d, r)), Nat.add(Calc.w(c), Out.w(r)), calc.put.w(c, d, r)) :
    K.Yes(Nat.is_le(_, Nat.add(Op.w(o, wx, wy), Out.w(r))))
  K.le.add.r(Calc.w(c), Op.w(o, wx, wy), Out.w(r), {\{Nt.Op.q1: t2; \{Nt.Op.succ: t2; \{Nt.Op.cons: t1; \{Nt.Op.snoc: t1; \{Nt.Op.to_u32: t2; \{Nt.Op.label: t3; \{Nt.Op.build: t1; \{Nt.Op.odd: t3; \{Nt.Op.data: t2; \{Nt.Op.prim: \{Nt.Prim.nat_add: t1; \{Nt.Prim.nat_sub: t1; \{Nt.Prim.nat_mul: t1; \{Nt.Prim.nat_double: cw.xy(x, x, wx, wx, hx, hx); \{Nt.Prim.nat_pred: t2; \{Nt.Prim.nat_div: t1; \{Nt.Prim.nat_mod: t1; \{Nt.Prim.u32_add: t1; \{Nt.Prim.u32_sub: t1; \{Nt.Prim.u32_mul: t1; \{Nt.Prim.u32_div: t1; \{Nt.Prim.u32_mod: t1; \{Nt.Prim.u32_and: t1; \{Nt.Prim.u32_or: t1; \{Nt.Prim.u32_xor: t1; \{Nt.Prim.u32_not: t2; \{Nt.Prim.u32_inc: t2; \{Nt.Prim.u32_shl: t2; \{Nt.Prim.u32_shr: t2; \{Nt.Prim.u32_shln: t1; \{Nt.Prim.u32_shrn: t1; \{Nt.Prim.u32_to_nat: t2; \{Nt.Prim.u32_count: _ => t2; \{Nt.Prim.u32_from_nat: t2; \{Nt.Prim.u32_fit: _ => (%K.add.comm(Nat.add(6n, wx), 6n) : K.Yes(Nat.is_le(Nat.add(add.of2(x), 6n), _)); K.le.add.r(add.of2(x), Nat.add(6n, wx), 6n, t2)); \{Nt.Prim.word_u32: _ => t2; \{Nt.Prim.word_nat: _ => t2; \{Nt.Prim.u32_word: t2; \{Nt.Prim.word_tail: _ => t2; \{Nt.Prim.f32: _ => t1; \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}; \{Nt.Op.move: t1; \{Nt.Op.adr: t2; \{Nt.Op.fwd: t2; \{Nt.Op.size: t1; \{Nt.Op.plus: t1; \{Nt.Op.minus: t1; \{Nt.Op.at: t1; \{Nt.Op.span: t1; \{Nt.Op.add: t1; \{Nt.Op.sub: t1; \{Nt.Op.half: t2; \{Nt.Op.words: t3; \{Nt.Op.slot: t1; \{Nt.Op.left: t3; \{Nt.Op.right: t3; \{Nt.Op.from: t3; \{Nt.Op.count: t3; \{Nt.Op.arr: t1; \{Nt.Op.num: t2; \{Nt.Op.mul: t1; \{Nt.Op.u32_of_num: t2; \{Nt.Op.share: t2; \{Nt.Op.keep: t1; \{Nt.Op.own: t1; \{Nt.Op.fresh: t2; \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : @o2: Nt.Op -> K.Yes(Nat.is_le(Calc.w(Cd.Op.calc(o2, x, y)), Op.w(o2, wx, wy)))}(o))

def Field.w(s: Nt.Special, +wx: Nat) -> Nat:
  match s:
    case Nt.Special.none{}:
      Nat.add(6n, wx)
    case _:
      Nat.add(Nat.add(6n, wx), Nat.add(Nat.add(6n, wx), Nat.add(4n, Nat.add(6n, wx))))

def field.put.special(+s0: Nt.Special, +i: Nat, +x: Cd.Ref, +wx: Nat, +d: Nat, +r: Cd.Out,
  +hx: Yes.w(x, wx)) ->
  K.Yes(Nat.is_le(Out.w(Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(Cd.Load.put(x, i, d, r)),
    Cd.Calc.put(Cd.Special.field(s0, i, x), d, Cd.Go(Cd.Out.count(r), Cd.Load.put(x, i, d, r))))),
    Nat.add(Nat.add(Nat.add(6n, wx), Nat.add(Nat.add(6n, wx), Nat.add(4n, Nat.add(6n, wx)))), Out.w(r)))):
  +t1 = cw.xc(x, wx, hx)
  +cell = Cd.Load.put(x, i, d, r)
  +go = Cd.Go(Cd.Out.count(r), cell)
  +sf = Cd.Special.field(s0, i, x)
  +calc = Cd.Calc.put(sf, d, go)
  +hcell : K.Yes(Nat.is_le(Out.w(cell), Nat.add(Nat.add(6n, wx), Out.w(r)))) =
    give.le.xc(Ma.Op.load{}, x, wx, Cd.Word32.k{U32.from_nat(i)}, Cd.Word32.k{0}, d, r, hx)
  +hgo = K.step.le(Out.w(go), 4n, Out.w(cell), Nat.add(6n, wx), Out.w(r), go.le4(Cd.Out.count(r), cell), hcell)
  +hcalc1 : K.Yes(Nat.is_le(Out.w(calc), Nat.add(Nat.add(6n, wx), Out.w(go)))) =
    (%Equal.sym(Nat, Out.w(calc), Nat.add(Calc.w(sf), Out.w(go)), calc.put.w(sf, d, go)) :
      K.Yes(Nat.is_le(_, Nat.add(Nat.add(6n, wx), Out.w(go))));
      K.le.add.r(Calc.w(sf), Nat.add(6n, wx), Out.w(go), {\{Nt.Special.succ: _ => t1; \{Nt.Special.wcon: \{Zero: K.le.trans(Nat.add(4n, Nat.add(Ref.w(x), 0n)), Nat.add(4n, wx), Nat.add(6n, wx), cw.xa(x, wx, hx), K.le.add.r(4n, 6n, wx, {==})); \{Succ: _ => t1; \{}}}; \{Nt.Special.zero: _ => t1; \{Nt.Special.wnil: _ => t1; \{Nt.Special.u32: _ => t1; \{Nt.Special.none: _ => t1; \{}}}}}}} : @s2: Nt.Special -> @i2: Nat -> K.Yes(Nat.is_le(Calc.w(Cd.Special.field(s2, i2, x)), Nat.add(6n, wx)))}(s0, i)))
  +hcalc = K.step.le(Out.w(calc), Nat.add(6n, wx), Out.w(go), Nat.add(4n, Nat.add(6n, wx)), Out.w(r), hcalc1, hgo)
  K.step.le(Out.w(Te2.Test.kind(x, cell, calc)), Nat.add(6n, wx), Out.w(calc), Nat.add(Nat.add(6n, wx), Nat.add(4n, Nat.add(6n, wx))), Out.w(r), ins.le.xc(Ma.Op.kind{}, x, wx, Cd.Word32.k{0}, Cd.Word32.k{64}, 0, Cd.Far(Cd.Out.count(cell), calc), calc, hx), hcalc)

def field.put.le(s: Nt.Special, +i: Nat, +x: Cd.Ref, +wx: Nat, +d: Nat, +r: Cd.Out,
  +hx: Yes.w(x, wx)) ->
  K.Yes(Nat.is_le(Out.w(Cd.Field.put(s, i, x, d, r)), Nat.add(Field.w(s, wx), Out.w(r)))):
  match s:
    case Nt.Special.none{}:
      give.le.xc(Ma.Op.load{}, x, wx, Cd.Word32.k{U32.from_nat(i)}, Cd.Word32.k{0}, d, r, hx)
    case Nt.Special.zero{}:
      field.put.special(s, i, x, wx, d, r, hx)
    case Nt.Special.succ{}:
      field.put.special(s, i, x, wx, d, r, hx)
    case Nt.Special.wnil{}:
      field.put.special(s, i, x, wx, d, r, hx)
    case Nt.Special.wcon{}:
      field.put.special(s, i, x, wx, d, r, hx)
    case Nt.Special.u32{}:
      field.put.special(s, i, x, wx, d, r, hx)

def grow.put.le(+b: U32, x: Cd.Ref, +d: Nat, +t: Nat, r: Cd.Out) ->
  K.Yes(Nat.is_le(Out.w(Cd.Grow.put(b, x, d, t, r)), Nat.add(60n, Out.w(r)))):
  match x r:
    case Cd.Ref.local{_} Cd.Out{_, _, +xs}:
      K.le.add.r(56n, 60n, Instrs.w(xs), {==})
    case Cd.Ref.const{_, _} Cd.Out{_, _, +xs}:
      K.le.refl(Nat.add(60n, Instrs.w(xs)))
    case Cd.Ref.cell{_, _} Cd.Out{_, _, +xs}:
      K.le.add.r(56n, 60n, Instrs.w(xs), {==})
    case Cd.Ref.reg{_} Cd.Out{_, _, +xs}:
      K.le.add.r(56n, 60n, Instrs.w(xs), {==})
    case Cd.Ref.any{} Cd.Out{_, _, +xs}:
      K.le.add.r(56n, 60n, Instrs.w(xs), {==})

# Expressions
# -----------

def Exp.w.go(e: Nt.Exp, need: Bool) -> Nat:
  match e:
    case Nt.Exp.loc{_}:
      Bool.pick(Nat, need, 0n, 4n)
    case Nt.Exp.imm{_}:
      Bool.pick(Nat, need, 0n, 6n)
    case Nt.Exp.reg{_}:
      Bool.pick(Nat, need, 0n, 4n)
    case Nt.Exp.load{+x, _}:
      Nat.add(Exp.w.go(x, True{}), Nat.add(6n, Exp.rw(x)))
    case Nt.Exp.field{k, +x, _}:
      Nat.add(Exp.w.go(x, True{}), Field.w(Nt.Special.of(k), Exp.rw(x)))
    case Nt.Exp.byte{+x, +y}:
      Nat.add(Exp.w.go(x, True{}), Nat.add(Exp.w.go(y, True{}), add.rw(x, y)))
    case Nt.Exp.op{o, +x, +y}:
      Nat.add(Exp.w.go(x, True{}), Nat.add(Exp.w.go(y, True{}), Op.w(o, Exp.rw(x), Exp.rw(y))))
    case Nt.Exp.if{o, +x, +y, a, b}:
      Nat.add(Exp.w.go(x, True{}), Nat.add(Exp.w.go(y, True{}), Nat.add(Test.w(o, Exp.rw(x), Exp.rw(y)), Nat.add(Exp.w.go(a, False{}), Nat.add(4n, Exp.w.go(b, False{}))))))

def Exp.w(e: Nt.Exp) -> Nat:
  Exp.w.go(e, False{})

def Exp.nw(e: Nt.Exp) -> Nat:
  Exp.w.go(e, True{})

def add.nw(+x: Nt.Exp, +y: Nt.Exp) -> Nat:
  Nat.add(Exp.nw(x), Nat.add(Exp.nw(y), Nat.add(4n, Nat.add(Exp.rw(x), Exp.rw(y)))))


def exp.nw.none(e: Nt.Exp, ok: Bool, h: K.No(Te2.is_some.of2(e, ok))) ->
  {Exp.w(e) == Exp.nw(e) : Nat}:
  match e:
    case Nt.Exp.loc{_}:
      K.ft({Exp.w(e) == Exp.nw(e) : Nat}, h)
    case Nt.Exp.imm{_}:
      K.ft({Exp.w(e) == Exp.nw(e) : Nat}, h)
    case Nt.Exp.reg{_}:
      K.ft({Exp.w(e) == Exp.nw(e) : Nat}, h)
    case Nt.Exp.load{_, _}:
      {==}
    case Nt.Exp.field{_, _, _}:
      {==}
    case Nt.Exp.byte{_, _}:
      {==}
    case Nt.Exp.op{_, _, _}:
      {==}
    case Nt.Exp.if{_, _, _, _, _}:
      {==}

def need.of(+x: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out,
  hp: K.Yes(Nat.is_le(Out.w(Cd.Exp.put(x, t, t, r)), Nat.add(Exp.w(x), Out.w(r))))) ->
  K.Yes(Nat.is_le(Out.w(Cd.Exp.need(x, ok, t, r)), Nat.add(Exp.nw(x), Out.w(r)))):
  {\{True: _ => L.le.up(Exp.nw(x), Out.w(r)); \{False: ef => (%exp.nw.none(x, ok, ef) : K.Yes(Nat.is_le(Out.w(Cd.Exp.put(x, t, t, r)), Nat.add(_, Out.w(r)))); hp); \{}}} : @b2: Bool -> @eb2: {Te2.is_some.of2(x, ok) == b2 : Bool} -> K.Yes(Nat.is_le(Out.w(Bool.pick(Cd.Out, b2, r, Cd.Exp.put(x, t, t, r))), Nat.add(Exp.nw(x), Out.w(r))))}(Te2.is_some.of2(x, ok), {==})

def exp.put.le(e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out) ->
  K.Yes(Nat.is_le(Out.w(Cd.Exp.put(e, d, t, r)), Nat.add(Exp.w(e), Out.w(r)))):
  match e:
    case Nt.Exp.loc{i}:
      give.le.x(Ma.Op.move{}, Cd.Ref.local{i}, 0n, d, r, {==})
    case Nt.Exp.imm{+w}:
      give.le.x(Ma.Op.move{}, Cd.Wd.ref(w), 2n, d, r, ref.w.le(Cd.Wd.ref(w)))
    case Nt.Exp.reg{i}:
      give.le.x(Ma.Op.move{}, Te.reg.of2(i), 0n, d, r, {==})
    case Nt.Exp.load{+x, +i}:
      +rx = Cd.Exp.ref(x, False{}, t)
      +o1 = Te.Give.move(e, t, d, r)
      +o2 = Cd.Load.put(rx, i, d, r)
      +r2 = Cd.Load.put(Cd.Ref.local{t}, i, d, r)
      +t1 = Cd.Exp.put(x, t, t, r2)
      +w = Nat.add(6n, Exp.rw(x))
      +h1 : K.Yes(Nat.is_le(Out.w(o1), Nat.add(Nat.add(Exp.nw(x), w), Out.w(r)))) =
        K.le.trans(Out.w(o1), Nat.add(4n, Out.w(r)), Nat.add(Nat.add(Exp.nw(x), w), Out.w(r)),
          give.le.x(Ma.Op.move{}, Cd.Exp.ref(e, True{}, t), 0n, d, r, exp.ref.w(e, True{}, t)),
          K.le.add.r(4n, Nat.add(Exp.nw(x), w), Out.w(r), K.le.trans(4n, w, Nat.add(Exp.nw(x), w),
              K.le.trans(4n, 6n, w, {==}, K.le.add(6n, Exp.rw(x))),
              L.le.up(Exp.nw(x), w))))
      +hr2 : K.Yes(Nat.is_le(Out.w(r2), Nat.add(w, Out.w(r)))) =
        K.le.trans(Out.w(r2), Nat.add(6n, Out.w(r)), Nat.add(w, Out.w(r)),
          give.le.xc(Ma.Op.load{}, Cd.Ref.local{t}, 0n, Cd.Word32.k{U32.from_nat(i)}, Cd.Word32.k{0}, d, r, {==}),
          K.le.add.r(6n, w, Out.w(r), K.le.add(6n, Exp.rw(x))))
      +h2 = {\{True: _ => K.le.trans(Out.w(o2), Nat.add(w, Out.w(r)), Nat.add(Nat.add(Exp.nw(x), w), Out.w(r)), give.le.xc(Ma.Op.load{}, rx, Exp.rw(x), Cd.Word32.k{U32.from_nat(i)}, Cd.Word32.k{0}, d, r, exp.ref.w(x, False{}, t)), K.le.add.r(w, Nat.add(Exp.nw(x), w), Out.w(r), L.le.up(Exp.nw(x), w))); \{False: ef => (%exp.nw.none(x, False{}, ef) : K.Yes(Nat.is_le(Out.w(t1), Nat.add(Nat.add(_, w), Out.w(r)))); K.step.le(Out.w(t1), Exp.w(x), Out.w(r2), w, Out.w(r), exp.put.le(x, t, t, r2), hr2)); \{}}} : @b3: Bool -> @eb2: {Te2.is_some.of4(x) == b3 : Bool} -> K.Yes(Nat.is_le(Out.w(Bool.pick(Cd.Out, b3, o2, t1)), Nat.add(Nat.add(Exp.nw(x), w), Out.w(r))))}(Te2.is_some.of4(x), {==})
      By.bool(Te2.is_some.of3(e), b2 => K.Yes(Nat.is_le(Out.w(Bool.pick(Cd.Out, b2, o1, Bool.pick(Cd.Out, Te2.is_some.of4(x), o2, t1))), Nat.add(Nat.add(Exp.nw(x), w), Out.w(r)))), h1, h2)
    case Nt.Exp.field{+k, +x, +i}:
      +o = Te.put.of(k, i, x, t, d, r)
      K.step.le(Out.w(Cd.Exp.need(x, False{}, t, o)), Exp.nw(x), Out.w(o), Field.w(Nt.Special.of(k), Exp.rw(x)), Out.w(r), need.of(x, False{}, t, o, exp.put.le(x, t, t, o)), field.put.le(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), Exp.rw(x), d, r, exp.ref.w(x, False{}, t)))
    case Nt.Exp.byte{+x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +o = Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r)
      +p = Cd.Exp.need(y, ok, u, o)
      +w = add.rw(x, y)
      +hp = K.step.le(Out.w(p), Exp.nw(y), Out.w(o), w, Out.w(r), need.of(y, ok, u, o, exp.put.le(y, u, u, o)), give.le.xy(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), Exp.rw(x), Exp.rw(y), d, r,
          exp.ref.w(x, True{}, t), exp.ref.w(y, ok, u)))
      K.step.le(Out.w(Cd.Exp.need(x, True{}, t, p)), Exp.nw(x), Out.w(p), Nat.add(Exp.nw(y), w), Out.w(r), need.of(x, True{}, t, p, exp.put.le(x, t, t, p)), hp)
    case Nt.Exp.op{+o, +x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +q = Cd.Calc.put(Te.calc.ref(o, x, t, y, ok, u), d, r)
      +p = Cd.Exp.need(y, ok, u, q)
      +hp = K.step.le(Out.w(p), Exp.nw(y), Out.w(q), Op.w(o, Exp.rw(x), Exp.rw(y)), Out.w(r), need.of(y, ok, u, q, exp.put.le(y, u, u, q)), op.calc.le(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), Exp.rw(x), Exp.rw(y), d, r,
          exp.ref.w(x, True{}, t), exp.ref.w(y, ok, u)))
      K.step.le(Out.w(Cd.Exp.need(x, True{}, t, p)), Exp.nw(x), Out.w(p), Nat.add(Exp.nw(y), Op.w(o, Exp.rw(x), Exp.rw(y))), Out.w(r), need.of(x, True{}, t, p, exp.put.le(x, t, t, p)), hp)
    case Nt.Exp.if{+o, +x, +y, +a, +b}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +m = Cd.Exp.put(b, d, t, r)
      +go = Cd.Go(Cd.Out.count(r), m)
      +h = Cd.Exp.put(a, d, t, go)
      +q = Te2.put.steps(o, x, t, y, ok, u, h, m)
      +p = Cd.Exp.need(y, ok, u, q)
      +tw = Test.w(o, Exp.rw(x), Exp.rw(y))
      +hgo = K.step.le(Out.w(go), 4n, Out.w(m), Exp.w(b), Out.w(r), go.le4(Cd.Out.count(r), m), exp.put.le(b, d, t, r))
      +hh = K.step.le(Out.w(h), Exp.w(a), Out.w(go), Nat.add(4n, Exp.w(b)), Out.w(r), exp.put.le(a, d, t, go), hgo)
      +hq = K.step.le(Out.w(q), tw, Out.w(h), Nat.add(Exp.w(a), Nat.add(4n, Exp.w(b))), Out.w(r), test.put.le(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), Exp.rw(x), Exp.rw(y), Cd.Out.count(h), Cd.Out.count(m), h,
          exp.ref.w(x, True{}, t), exp.ref.w(y, ok, u)), hh)
      +hp = K.step.le(Out.w(p), Exp.nw(y), Out.w(q), Nat.add(tw, Nat.add(Exp.w(a), Nat.add(4n, Exp.w(b)))), Out.w(r), need.of(y, ok, u, q, exp.put.le(y, u, u, q)), hq)
      K.step.le(Out.w(Cd.Exp.need(x, True{}, t, p)), Exp.nw(x), Out.w(p), Nat.add(Exp.nw(y), Nat.add(tw, Nat.add(Exp.w(a), Nat.add(4n, Exp.w(b))))), Out.w(r), need.of(x, True{}, t, p, exp.put.le(x, t, t, p)), hp)

def exp.need.le(+x: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out) ->
  K.Yes(Nat.is_le(Out.w(Cd.Exp.need(x, ok, t, r)), Nat.add(Exp.nw(x), Out.w(r)))):
  need.of(x, ok, t, r, exp.put.le(x, t, t, r))

# Jumps, Gotos, Calls, Cells
# --------------------------

def args.one.le(+one: Ma.Op, +x: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out) ->
  K.Yes(Nat.is_le(Out.w(Cd.Args.one(one, x, i, t, r)), Nat.add(Nat.add(Exp.nw(x), Nat.add(4n, Exp.rw(x))), Out.w(r)))):
  +p = Cd.Put(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r)
  K.step.le(Out.w(Cd.Exp.need(x, True{}, t, p)), Exp.nw(x), Out.w(p), Nat.add(4n, Exp.rw(x)), Out.w(r), exp.need.le(x, True{}, t, p), ins.le.x(one, Cd.Exp.ref(x, True{}, t), Exp.rw(x), 0, Cd.Word32.k{U32.from_nat(i)}, r, exp.ref.w(x, True{}, t)))

def args.two.le(+two: Ma.Op, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out) ->
  K.Yes(Nat.is_le(Out.w(Cd.Args.two(two, x, y, i, t, r)), Nat.add(add.nw(x, y), Out.w(r)))):
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  +p = Cd.Put(two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r)
  +q = Cd.Exp.need(y, ok, u, p)
  +w = add.rw(x, y)
  +hq = K.step.le(Out.w(q), Exp.nw(y), Out.w(p), w, Out.w(r), exp.need.le(y, ok, u, p), ins.le.xy(two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), Exp.rw(x), Exp.rw(y), 0, Cd.Word32.k{U32.from_nat(i)}, r,
      exp.ref.w(x, True{}, t), exp.ref.w(y, ok, u)))
  K.step.le(Out.w(Cd.Exp.need(x, True{}, t, q)), Exp.nw(x), Out.w(q), Nat.add(Exp.nw(y), w), Out.w(r), exp.need.le(x, True{}, t, q), hq)

def Jump.w(es: List<&2, Nt.Exp>) -> Nat:
  match es:
    case Nil{}:
      4n
    case Con{+x, Nil{}}:
      Nat.add(Exp.nw(x), Nat.add(4n, Exp.rw(x)))
    case Con{+x, Con{+y, Nil{}}}:
      add.nw(x, y)
    case Con{+x, Con{+y, Con{z, rest}}}:
      Nat.add(add.nw(x, y), Jump.w(Con{z, rest}))

def jump.put.le(es: List<&2, Nt.Exp>, +f: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out) ->
  K.Yes(Nat.is_le(Out.w(Cd.Jump.put(es, f, i, t, r)), Nat.add(Jump.w(es), Out.w(r)))):
  match es:
    case Nil{}:
      ins.le4(Ma.Op.jump{}, 0, f, r)
    case Con{+x, Nil{}}:
      +l = Te2.Last.jump_one(x, t, i, f, r)
      K.step.le(Out.w(Cd.Exp.need(x, False{}, t, l)), Exp.nw(x), Out.w(l), Nat.add(4n, Exp.rw(x)), Out.w(r), exp.need.le(x, False{}, t, l), ins.le.x(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Exp.rw(x), U32.from_nat(i), f, r, exp.ref.w(x, False{}, t)))
    case Con{+x, Con{+y, Nil{}}}:
      +u = Cd.Exp.next(x, False{}, t)
      +l = Te2.Last.jump_two(x, t, y, u, i, f, r)
      +q = Cd.Exp.need(y, False{}, u, l)
      +w = add.rw(x, y)
      +hq = K.step.le(Out.w(q), Exp.nw(y), Out.w(l), w, Out.w(r), exp.need.le(y, False{}, u, l), ins.le.xy(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), Exp.rw(x), Exp.rw(y), U32.from_nat(i), f, r,
          exp.ref.w(x, False{}, t), exp.ref.w(y, False{}, u)))
      K.step.le(Out.w(Cd.Exp.need(x, False{}, t, q)), Exp.nw(x), Out.w(q), Nat.add(Exp.nw(y), w), Out.w(r), exp.need.le(x, False{}, t, q), hq)
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +tail = Cd.Jump.put(Con{z, rest}, f, 2n+i, t, r)
      K.step.le(Out.w(Cd.Args.two(Ma.Op.arg_two{}, x, y, i, t, tail)), add.nw(x, y), Out.w(tail), Jump.w(Con{z, rest}), Out.w(r), args.two.le(Ma.Op.arg_two{}, x, y, i, t, tail), jump.put.le(Con{z, rest}, f, 2n+i, t, r))

def Goto.w(es: List<&2, Nt.Exp>, +g: Nt.Exp) -> Nat:
  match es:
    case Nil{}:
      Nat.add(Exp.nw(g), Nat.add(4n, Exp.rw(g)))
    case Con{+y, Nil{}}:
      add.nw(g, y)
    case Con{+x, Con{y, Nil{}}}:
      Nat.add(Nat.add(Exp.nw(x), Nat.add(4n, Exp.rw(x))), Goto.w(Con{y, Nil{}}, g))
    case Con{+x, Con{+y, Con{z, rest}}}:
      Nat.add(add.nw(x, y), Goto.w(Con{z, rest}, g))

def goto.put.le(es: List<&2, Nt.Exp>, +g: Nt.Exp, +n: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out) ->
  K.Yes(Nat.is_le(Out.w(Cd.Goto.put(es, g, n, i, t, r)), Nat.add(Goto.w(es, g), Out.w(r)))):
  match es:
    case Nil{}:
      +l = Te2.Last.goto(g, t, n, r)
      K.step.le(Out.w(Cd.Exp.need(g, False{}, t, l)), Exp.nw(g), Out.w(l), Nat.add(4n, Exp.rw(g)), Out.w(r), exp.need.le(g, False{}, t, l), ins.le.x(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Exp.rw(g), 0, n, r, exp.ref.w(g, False{}, t)))
    case Con{+y, Nil{}}:
      +u = Cd.Exp.next(g, False{}, t)
      +l = Te2.Last.goto_one(g, t, y, u, i, n, r)
      +q = Cd.Exp.need(y, False{}, u, l)
      +w = add.rw(g, y)
      +hq = K.step.le(Out.w(q), Exp.nw(y), Out.w(l), w, Out.w(r), exp.need.le(y, False{}, u, l), ins.le.xy(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), Exp.rw(g), Exp.rw(y), U32.from_nat(i), n, r,
          exp.ref.w(g, False{}, t), exp.ref.w(y, False{}, u)))
      K.step.le(Out.w(Cd.Exp.need(g, False{}, t, q)), Exp.nw(g), Out.w(q), Nat.add(Exp.nw(y), w), Out.w(r), exp.need.le(g, False{}, t, q), hq)
    case Con{+x, Con{+y, Nil{}}}:
      +tail = Cd.Goto.put(Con{y, Nil{}}, g, n, 1n+i, t, r)
      K.step.le(Out.w(Cd.Args.one(Ma.Op.arg{}, x, i, t, tail)), Nat.add(Exp.nw(x), Nat.add(4n, Exp.rw(x))), Out.w(tail), Goto.w(Con{y, Nil{}}, g), Out.w(r), args.one.le(Ma.Op.arg{}, x, i, t, tail), goto.put.le(Con{y, Nil{}}, g, n, 1n+i, t, r))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +tail = Cd.Goto.put(Con{z, rest}, g, n, 2n+i, t, r)
      K.step.le(Out.w(Cd.Args.two(Ma.Op.arg_two{}, x, y, i, t, tail)), add.nw(x, y), Out.w(tail), Goto.w(Con{z, rest}, g), Out.w(r), args.two.le(Ma.Op.arg_two{}, x, y, i, t, tail), goto.put.le(Con{z, rest}, g, n, 2n+i, t, r))

def Call.w(es: List<&2, Nt.Exp>) -> Nat:
  match es:
    case Nil{}:
      6n
    case Con{+x, Nil{}}:
      Nat.add(Exp.nw(x), Nat.add(4n, Nat.add(Exp.rw(x), 2n)))
    case Con{+x, Con{y, Nil{}}}:
      Nat.add(Nat.add(Exp.nw(x), Nat.add(4n, Exp.rw(x))), Call.w(Con{y, Nil{}}))
    case Con{+x, Con{+y, Con{z, rest}}}:
      Nat.add(add.nw(x, y), Call.w(Con{z, rest}))

def call.put.le(es: List<&2, Nt.Exp>, +f: Cd.Ref, +d: Nat, +i: Nat, +t: Nat, +r: Cd.Out) ->
  K.Yes(Nat.is_le(Out.w(Cd.Call.put(es, f, d, i, t, r)), Nat.add(Call.w(es), Out.w(r)))):
  match es:
    case Nil{}:
      +l = Te2.Last.call(f, d, r)
      %Equal.sym(Nat, Out.w(Cd.Out.uses(l, d)), Out.w(l), out.uses.w(l, d)) :
        K.Yes(Nat.is_le(_, Nat.add(6n, Out.w(r))))
      (+i2 : Cd.Instr = Cd.Instr{Ma.Op.call{}, Cd.Ref.any{}, f, 0, Cd.Word32.k{U32.from_nat(d)}}; %Equal.sym(Nat, Out.w(Cd.Out.ins(r, i2)), Nat.add(Instr.w(i2), Out.w(r)), out.ins.w(r, i2)) : K.Yes(Nat.is_le(_, Nat.add(Nat.add(4n, 2n), Out.w(r)))); K.le.add.r(Instr.w(i2), Nat.add(4n, 2n), Out.w(r), K.le.mono(4n, Ref.w(f), 2n, ref.w.le(f))))
    case Con{+x, Nil{}}:
      +l = Te2.Last.call_one(x, t, f, i, d, r)
      +lu = Cd.Out.uses(l, d)
      +w = Nat.add(4n, Nat.add(Exp.rw(x), 2n))
      +hlu : K.Yes(Nat.is_le(Out.w(lu), Nat.add(w, Out.w(r)))) =
        (%Equal.sym(Nat, Out.w(lu), Out.w(l), out.uses.w(l, d)) : K.Yes(Nat.is_le(_, Nat.add(w, Out.w(r))));
          ins.le.xy(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, Exp.rw(x), 2n, U32.from_nat(i), Cd.Word32.k{U32.from_nat(d)}, r,
            exp.ref.w(x, False{}, t), ref.w.le(f)))
      K.step.le(Out.w(Te2.need.of2(x, t, lu)), Exp.nw(x), Out.w(lu), w, Out.w(r), exp.need.le(x, False{}, t, lu), hlu)
    case Con{+x, Con{+y, Nil{}}}:
      +tail = Cd.Call.put(Con{y, Nil{}}, f, d, 1n+i, t, r)
      K.step.le(Out.w(Cd.Args.one(Ma.Op.call_arg{}, x, i, t, tail)), Nat.add(Exp.nw(x), Nat.add(4n, Exp.rw(x))), Out.w(tail), Call.w(Con{y, Nil{}}), Out.w(r), args.one.le(Ma.Op.call_arg{}, x, i, t, tail), call.put.le(Con{y, Nil{}}, f, d, 1n+i, t, r))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +tail = Cd.Call.put(Con{z, rest}, f, d, 2n+i, t, r)
      K.step.le(Out.w(Cd.Args.two(Ma.Op.call_arg_two{}, x, y, i, t, tail)), add.nw(x, y), Out.w(tail), Call.w(Con{z, rest}), Out.w(r), args.two.le(Ma.Op.call_arg_two{}, x, y, i, t, tail), call.put.le(Con{z, rest}, f, d, 2n+i, t, r))

def Exps.nw(es: List<&2, Nt.Exp>) -> Nat:
  match es:
    case Nil{}:
      0n
    case Con{e, rest}:
      Nat.add(Exp.nw(e), Exps.nw(rest))

def exps.need.le(es: List<&2, Nt.Exp>, +t: Nat, +r: Cd.Out) ->
  K.Yes(Nat.is_le(Out.w(Cd.Exps.need(es, t, r)), Nat.add(Exps.nw(es), Out.w(r)))):
  match es:
    case Nil{}:
      K.le.refl(Out.w(r))
    case Con{+e, +rest}:
      +tail = Cd.Exps.need(rest, Cd.Exp.next(e, False{}, t), r)
      K.step.le(Out.w(Te2.need.of2(e, t, tail)), Exp.nw(e), Out.w(tail), Exps.nw(rest), Out.w(r), exp.need.le(e, False{}, t, tail), exps.need.le(rest, Cd.Exp.next(e, False{}, t), r))

def Fields.w(es: List<&2, Nt.Exp>) -> Nat:
  match es:
    case Nil{}:
      0n
    case Con{x, Nil{}}:
      Nat.add(4n, Exp.rw(x))
    case Con{x, Con{y, rest}}:
      Nat.add(add.rw(x, y), Fields.w(rest))

def fields.put.le(es: List<&2, Nt.Exp>, +i: Nat, +t: Nat, +r: Cd.Out) ->
  K.Yes(Nat.is_le(Out.w(Cd.Fields.put(es, i, t, r)), Nat.add(Fields.w(es), Out.w(r)))):
  match es:
    case Nil{}:
      K.le.refl(Out.w(r))
    case Con{+x, Nil{}}:
      ins.le.x(Ma.Op.cell{}, Cd.Exp.ref(x, False{}, t), Exp.rw(x), 0, Cd.Word32.k{U32.from_nat(i)}, r, exp.ref.w(x, False{}, t))
    case Con{+x, Con{+y, +rest}}:
      +u = Cd.Exp.next(x, False{}, t)
      +v = Cd.Exp.next(y, False{}, u)
      +tail = Cd.Fields.put(rest, 2n+i, v, r)
      K.step.le(Out.w(Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, tail)), add.rw(x, y), Out.w(tail), Fields.w(rest), Out.w(r), ins.le.xy(Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), Exp.rw(x), Exp.rw(y), 0, Cd.Word32.k{U32.from_nat(i)}, tail,
          exp.ref.w(x, False{}, t), exp.ref.w(y, False{}, u)), fields.put.le(rest, 2n+i, v, r))

def Cell.fields.w(t: Nt.Cell, +es: List<&2, Nt.Exp>) -> Nat:
  match t es:
    case Nt.Cell.pair{Bk.Quan.Q0{}} Con{+x, Con{+y, Nil{}}}:
      Nat.add(Exp.nw(x), Nat.add(Exp.nw(y), Nat.add(Nat.add(4n, Exp.rw(y)), Nat.add(4n, Exp.rw(x)))))
    case _ Con{+x, Con{+y, Nil{}}}:
      add.nw(x, y)
    case _ +es0:
      Nat.add(Exps.nw(es0), Fields.w(es0))

def cell.fields.two.le(+x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out) ->
  K.Yes(Nat.is_le(Out.w(Cd.Exp.need(x, True{}, i, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, i), Cd.Exp.next(x, True{}, i),
    Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Te.ref.ok2(y, x, i), 0n, r)))),
    Nat.add(add.nw(x, y), Out.w(r)))):
  +u = Cd.Exp.next(x, True{}, i)
  +ok = Cd.Exp.ok2(x, True{}, i)
  +p = Te2.Put.cell_two(x, i, y, ok, u, r)
  +q = Cd.Exp.need(y, ok, u, p)
  +w = add.rw(x, y)
  +hq = K.step.le(Out.w(q), Exp.nw(y), Out.w(p), w, Out.w(r), exp.need.le(y, ok, u, p), ins.le.xy(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), Exp.rw(x), Exp.rw(y), 0, Cd.Word32.k{0}, r,
      exp.ref.w(x, True{}, i), exp.ref.w(y, ok, u)))
  K.step.le(Out.w(Cd.Exp.need(x, True{}, i, q)), Exp.nw(x), Out.w(q), Nat.add(Exp.nw(y), w), Out.w(r), exp.need.le(x, True{}, i, q), hq)

def cell.fields.gen.le(+es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out) ->
  K.Yes(Nat.is_le(Out.w(Te2.need.put(es, i, r)),
    Nat.add(Nat.add(Exps.nw(es), Fields.w(es)), Out.w(r)))):
  +fp = Cd.Fields.put(es, 0n, i, r)
  K.step.le(Out.w(Cd.Exps.need(es, i, fp)), Exps.nw(es), Out.w(fp), Fields.w(es), Out.w(r), exps.need.le(es, i, fp), fields.put.le(es, 0n, i, r))

def cell.fields.le(t: Nt.Cell, es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out) ->
  K.Yes(Nat.is_le(Out.w(Cd.Cell.fields(t, es, i, r)), Nat.add(Cell.fields.w(t, es), Out.w(r)))):
  match t es:
    case Nt.Cell.pair{Bk.Quan.Q0{}} Con{+x, Con{+y, Nil{}}}:
      +u = Cd.Exp.next(x, False{}, i)
      +p1 = Te2.Put.store(x, i, r)
      +p2 = Te2.Put.cell(y, u, p1)
      +q = Cd.Exp.need(y, True{}, u, p2)
      +w = Nat.add(Nat.add(4n, Exp.rw(y)), Nat.add(4n, Exp.rw(x)))
      +hp2 = K.step.le(Out.w(p2), Nat.add(4n, Exp.rw(y)), Out.w(p1), Nat.add(4n, Exp.rw(x)), Out.w(r), ins.le.x(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Exp.rw(y), 0, Cd.Word32.k{1}, p1, exp.ref.w(y, True{}, u)), (+i2 : Cd.Instr = Cd.Instr{Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0, Cd.Word32.k{0}}; %Equal.sym(Nat, Out.w(Cd.Out.ins(r, i2)), Nat.add(Instr.w(i2), Out.w(r)), out.ins.w(r, i2)) : K.Yes(Nat.is_le(_, Nat.add(Nat.add(4n, Exp.rw(x)), Out.w(r)))); K.le.add.r(Instr.w(i2), Nat.add(4n, Exp.rw(x)), Out.w(r), K.le.mono(4n, Ref.w(Cd.Exp.ref(x, False{}, i)), Exp.rw(x), exp.ref.w(x, False{}, i)))))
      +hq = K.step.le(Out.w(q), Exp.nw(y), Out.w(p2), w, Out.w(r), exp.need.le(y, True{}, u, p2), hp2)
      K.step.le(Out.w(Cd.Exp.need(x, False{}, i, q)), Exp.nw(x), Out.w(q), Nat.add(Exp.nw(y), w), Out.w(r), exp.need.le(x, False{}, i, q), hq)
    case Nt.Cell.pair{Bk.Quan.Q1{}} Con{x, Con{y, Nil{}}}:
      cell.fields.two.le(x, y, i, r)
    case Nt.Cell.pair{Bk.Quan.Q2{}} Con{x, Con{y, Nil{}}}:
      cell.fields.two.le(x, y, i, r)
    case Nt.Cell.ctor{_, _} Con{x, Con{y, Nil{}}}:
      cell.fields.two.le(x, y, i, r)
    case Nt.Cell.con{} Con{x, Con{y, Nil{}}}:
      cell.fields.two.le(x, y, i, r)
    case Nt.Cell.fun{} Con{x, Con{y, Nil{}}}:
      cell.fields.two.le(x, y, i, r)
    case Nt.Cell.exp{} Con{x, Con{y, Nil{}}}:
      cell.fields.two.le(x, y, i, r)
    case Nt.Cell.frame{} Con{x, Con{y, Nil{}}}:
      cell.fields.two.le(x, y, i, r)
    case Nt.Cell.pair{Bk.Quan.Q0{}} Nil{}:
      cell.fields.gen.le(es, i, r)
    case Nt.Cell.pair{Bk.Quan.Q0{}} Con{_, Nil{}}:
      cell.fields.gen.le(es, i, r)
    case Nt.Cell.pair{Bk.Quan.Q0{}} Con{_, Con{_, Con{_, _}}}:
      cell.fields.gen.le(es, i, r)
    case Nt.Cell.pair{Bk.Quan.Q1{}} Nil{}:
      cell.fields.gen.le(es, i, r)
    case Nt.Cell.pair{Bk.Quan.Q1{}} Con{_, Nil{}}:
      cell.fields.gen.le(es, i, r)
    case Nt.Cell.pair{Bk.Quan.Q1{}} Con{_, Con{_, Con{_, _}}}:
      cell.fields.gen.le(es, i, r)
    case Nt.Cell.pair{Bk.Quan.Q2{}} Nil{}:
      cell.fields.gen.le(es, i, r)
    case Nt.Cell.pair{Bk.Quan.Q2{}} Con{_, Nil{}}:
      cell.fields.gen.le(es, i, r)
    case Nt.Cell.pair{Bk.Quan.Q2{}} Con{_, Con{_, Con{_, _}}}:
      cell.fields.gen.le(es, i, r)
    case Nt.Cell.ctor{_, _} Nil{}:
      cell.fields.gen.le(es, i, r)
    case Nt.Cell.ctor{_, _} Con{_, Nil{}}:
      cell.fields.gen.le(es, i, r)
    case Nt.Cell.ctor{_, _} Con{_, Con{_, Con{_, _}}}:
      cell.fields.gen.le(es, i, r)
    case Nt.Cell.con{} Nil{}:
      cell.fields.gen.le(es, i, r)
    case Nt.Cell.con{} Con{_, Nil{}}:
      cell.fields.gen.le(es, i, r)
    case Nt.Cell.con{} Con{_, Con{_, Con{_, _}}}:
      cell.fields.gen.le(es, i, r)
    case Nt.Cell.fun{} Nil{}:
      cell.fields.gen.le(es, i, r)
    case Nt.Cell.fun{} Con{_, Nil{}}:
      cell.fields.gen.le(es, i, r)
    case Nt.Cell.fun{} Con{_, Con{_, Con{_, _}}}:
      cell.fields.gen.le(es, i, r)
    case Nt.Cell.exp{} Nil{}:
      cell.fields.gen.le(es, i, r)
    case Nt.Cell.exp{} Con{_, Nil{}}:
      cell.fields.gen.le(es, i, r)
    case Nt.Cell.exp{} Con{_, Con{_, Con{_, _}}}:
      cell.fields.gen.le(es, i, r)
    case Nt.Cell.frame{} Nil{}:
      cell.fields.gen.le(es, i, r)
    case Nt.Cell.frame{} Con{_, Nil{}}:
      cell.fields.gen.le(es, i, r)
    case Nt.Cell.frame{} Con{_, Con{_, Con{_, _}}}:
      cell.fields.gen.le(es, i, r)

def Cell.w(t: Nt.Cell, es: List<&2, Nt.Exp>) -> Nat:
  Nat.add(Cell.fields.w(t, es), 8n)

# Instructions and Functions
# --------------------------

def Ins.w(c: Nt.Ins) -> Nat:
  match c:
    case Nt.Ins.let{e, d}:
      Nat.add(Exp.w(e), Ins.w(d))
    case Nt.Ins.if{o, +x, +y, a, b}:
      Nat.add(Exp.nw(x), Nat.add(Exp.nw(y), Nat.add(Test.w(o, Exp.rw(x), Exp.rw(y)), Nat.add(Ins.w(a), Ins.w(b)))))
    case Nt.Ins.cell{t, es, d}:
      Nat.add(Cell.w(t, es), Ins.w(d))
    case Nt.Ins.call{_, es, d}:
      Nat.add(Call.w(es), Ins.w(d))
    case Nt.Ins.fix{o, +x, +y, a, _, es, d}:
      Nat.add(Exp.nw(x), Nat.add(Exp.nw(y), Nat.add(Test.w(o, Exp.rw(x), Exp.rw(y)), Nat.add(Exp.w(a), Nat.add(4n, Nat.add(Call.w(es), Nat.add(12n, Ins.w(d))))))))
    case Nt.Ins.store{+a, _, +e, d}:
      Nat.add(Exp.nw(a), Nat.add(Exp.nw(e), Nat.add(add.rw(a, e), Ins.w(d))))
    case Nt.Ins.set{_, +e, d}:
      Nat.add(Exp.nw(e), Nat.add(Nat.add(4n, Exp.rw(e)), Ins.w(d)))
    case Nt.Ins.put{+a, +x, +e, d}:
      Nat.add(Exp.nw(a), Nat.add(Exp.nw(x), Nat.add(add.rw(a, x), Nat.add(Exp.nw(e), Nat.add(Nat.add(4n, Exp.rw(e)), Ins.w(d))))))
    case Nt.Ins.grow{e, d}:
      Nat.add(Exp.nw(e), Nat.add(60n, Ins.w(d)))
    case Nt.Ins.flat_get{+e, d}:
      Nat.add(Exp.nw(e), Nat.add(Nat.add(4n, Exp.rw(e)), Ins.w(d)))
    case Nt.Ins.flat_set{+a, +e, d}:
      Nat.add(Exp.nw(a), Nat.add(Exp.nw(e), Nat.add(add.rw(a, e), Ins.w(d))))
    case Nt.Ins.flat_grow{e, d}:
      Nat.add(Exp.nw(e), Nat.add(60n, Ins.w(d)))
    case Nt.Ins.jump{_, es}:
      Jump.w(es)
    case Nt.Ins.goto{e, es}:
      Goto.w(es, e)
    case Nt.Ins.ret{+e}:
      Nat.add(Exp.nw(e), Nat.add(4n, Exp.rw(e)))
    case Nt.Ins.trap{}:
      4n

def ins.code.le(c: Nt.Ins, +n: Nat, +r: Cd.Out) ->
  K.Yes(Nat.is_le(Out.w(Cd.Ins.code(c, n, r)), Nat.add(Ins.w(c), Out.w(r)))):
  match c:
    case Nt.Ins.let{+e, +d}:
      +cd = Cd.Ins.code(d, 1n+n, r)
      K.step.le(Out.w(Cd.Exp.put(e, n, n, cd)), Exp.w(e), Out.w(cd), Ins.w(d), Out.w(r), exp.put.le(e, n, n, cd), ins.code.le(d, 1n+n, r))
    case Nt.Ins.if{+o, +x, +y, +a, +b}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +m = Cd.Ins.code(b, n, r)
      +h = Cd.Ins.code(a, n, m)
      +q = Te2.put.steps(o, x, n, y, ok, u, h, m)
      +p = Cd.Exp.need(y, ok, u, q)
      +tw = Test.w(o, Exp.rw(x), Exp.rw(y))
      +hh = K.step.le(Out.w(h), Ins.w(a), Out.w(m), Ins.w(b), Out.w(r), ins.code.le(a, n, m), ins.code.le(b, n, r))
      +hq = K.step.le(Out.w(q), tw, Out.w(h), Nat.add(Ins.w(a), Ins.w(b)), Out.w(r), test.put.le(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u), Exp.rw(x), Exp.rw(y), Cd.Out.count(h), Cd.Out.count(m), h,
          exp.ref.w(x, True{}, n), exp.ref.w(y, ok, u)), hh)
      +hp = K.step.le(Out.w(p), Exp.nw(y), Out.w(q), Nat.add(tw, Nat.add(Ins.w(a), Ins.w(b))), Out.w(r), exp.need.le(y, ok, u, q), hq)
      K.step.le(Out.w(Cd.Exp.need(x, True{}, n, p)), Exp.nw(x), Out.w(p), Nat.add(Exp.nw(y), Nat.add(tw, Nat.add(Ins.w(a), Ins.w(b)))), Out.w(r), exp.need.le(x, True{}, n, p), hp)
    case Nt.Ins.cell{+t, +es, +d}:
      +cd = Cd.Ins.code(d, 1n+n, r)
      K.step.le(Out.w(Cd.Cell.put(t, es, n, cd)), Cell.w(t, es), Out.w(cd), Ins.w(d), Out.w(r), (+g = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(t), 0), Cd.Ref.const{Te2.k.Low8(es), Te.high.of2(t)}, n, cd); K.step.le(Out.w(Cd.Cell.fields(t, es, n, g)), Cell.fields.w(t, es), Out.w(g), 8n, Out.w(cd), cell.fields.le(t, es, n, g), give.le.xy(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(t), 0), Cd.Ref.const{Te2.k.Low8(es), Te.high.of2(t)}, 2n, 2n, n, cd, {==}, {==}))), ins.code.le(d, 1n+n, r))
    case Nt.Ins.call{+u, +es, +d}:
      +cd = Cd.Ins.code(d, 1n+n, r)
      K.step.le(Out.w(Cd.Call.put(es, Te.const.fn(u), n, 0n, n, cd)), Call.w(es), Out.w(cd), Ins.w(d), Out.w(r), call.put.le(es, Te.const.fn(u), n, 0n, n, cd), ins.code.le(d, 1n+n, r))
    case Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +q = Cd.Ins.code(d, 1n+n, r)
      +ret = Te.Put.return(q)
      +tst = Te.Test.eq(n, q, ret)
      +m = Cd.Call.put(es, Te.const.fn(f), n, 0n, n, tst)
      +go = Cd.Go(Cd.Out.count(q), m)
      +h = Cd.Exp.put(a, n, n, go)
      +st = Te2.put.steps(o, x, n, y, ok, u, h, m)
      +p = Cd.Exp.need(y, ok, u, st)
      +tw = Test.w(o, Exp.rw(x), Exp.rw(y))
      +hret = K.step.le(Out.w(ret), 6n, Out.w(q), Ins.w(d), Out.w(r), ins.le.x(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), 2n, 0, Cd.Word32.k{0}, q, ref.w.le(Cd.Wd.ref(Nt.Status.none()))), ins.code.le(d, 1n+n, r))
      +htst = K.step.le(Out.w(tst), 6n, Out.w(ret), Nat.add(6n, Ins.w(d)), Out.w(r), ins.le.loc.y(Ma.Op.eq{}, n, Cd.None64(), 2n, 0, Cd.Far(Cd.Out.count(q), ret), ret, {==}), hret)
      +hm = K.step.le(Out.w(m), Call.w(es), Out.w(tst), Nat.add(12n, Ins.w(d)), Out.w(r), call.put.le(es, Te.const.fn(f), n, 0n, n, tst), htst)
      +hgo = K.step.le(Out.w(go), 4n, Out.w(m), Nat.add(Call.w(es), Nat.add(12n, Ins.w(d))), Out.w(r), go.le4(Cd.Out.count(q), m), hm)
      +hh = K.step.le(Out.w(h), Exp.w(a), Out.w(go), Nat.add(4n, Nat.add(Call.w(es), Nat.add(12n, Ins.w(d)))), Out.w(r), exp.put.le(a, n, n, go), hgo)
      +hst = K.step.le(Out.w(st), tw, Out.w(h), Nat.add(Exp.w(a), Nat.add(4n, Nat.add(Call.w(es), Nat.add(12n, Ins.w(d))))), Out.w(r), test.put.le(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u), Exp.rw(x), Exp.rw(y), Cd.Out.count(h), Cd.Out.count(m), h,
          exp.ref.w(x, True{}, n), exp.ref.w(y, ok, u)), hh)
      +hp = K.step.le(Out.w(p), Exp.nw(y), Out.w(st), Nat.add(tw, Nat.add(Exp.w(a), Nat.add(4n, Nat.add(Call.w(es), Nat.add(12n, Ins.w(d)))))), Out.w(r), exp.need.le(y, ok, u, st), hst)
      K.step.le(Out.w(Cd.Exp.need(x, True{}, n, p)), Exp.nw(x), Out.w(p), Nat.add(Exp.nw(y), Nat.add(tw, Nat.add(Exp.w(a), Nat.add(4n, Nat.add(Call.w(es), Nat.add(12n, Ins.w(d))))))), Out.w(r), exp.need.le(x, True{}, n, p), hp)
    case Nt.Ins.store{+a, +i, +e, +d}:
      +u = Cd.Exp.next(a, False{}, n)
      +cd = Cd.Ins.code(d, n, r)
      +put = Cd.Put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, n), Cd.Exp.ref(e, True{}, u), i, cd)
      +p = Cd.Exp.need(e, True{}, u, put)
      +w = add.rw(a, e)
      +hput = K.step.le(Out.w(put), w, Out.w(cd), Ins.w(d), Out.w(r), ins.le.xy(Ma.Op.store{}, Cd.Exp.ref(a, False{}, n), Cd.Exp.ref(e, True{}, u), Exp.rw(a), Exp.rw(e), 0, Cd.Word32.k{U32.from_nat(i)}, cd,
          exp.ref.w(a, False{}, n), exp.ref.w(e, True{}, u)), ins.code.le(d, n, r))
      +hp = K.step.le(Out.w(p), Exp.nw(e), Out.w(put), Nat.add(w, Ins.w(d)), Out.w(r), exp.need.le(e, True{}, u, put), hput)
      K.step.le(Out.w(Cd.Exp.need(a, False{}, n, p)), Exp.nw(a), Out.w(p), Nat.add(Exp.nw(e), Nat.add(w, Ins.w(d))), Out.w(r), exp.need.le(a, False{}, n, p), hp)
    case Nt.Ins.set{+i, +e, +d}:
      +cd = Cd.Ins.code(d, n, r)
      +rg = Cd.Reg.put(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, n), cd)
      +w = Nat.add(4n, Exp.rw(e))
      +hrg = K.step.le(Out.w(rg), w, Out.w(cd), Ins.w(d), Out.w(r), ins.le.x(Ma.Op.set{}, Cd.Exp.ref(e, True{}, n), Exp.rw(e), 0, Cd.Word32.k{U32.add(8, U32.from_nat(i))}, cd,
          exp.ref.w(e, True{}, n)), ins.code.le(d, n, r))
      K.step.le(Out.w(Cd.Exp.need(e, True{}, n, rg)), Exp.nw(e), Out.w(rg), Nat.add(w, Ins.w(d)), Out.w(r), exp.need.le(e, True{}, n, rg), hrg)
    case Nt.Ins.put{+a, +x, +e, +d}:
      +u = Cd.Exp.next(a, True{}, n)
      +ok = Cd.Exp.ok2(a, True{}, n)
      +cd = Cd.Ins.code(d, n, r)
      +pt = Te.Put.put(n, e, cd)
      +ne = Cd.Exp.need(e, True{}, 1n+n, pt)
      +gv = Cd.Give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(x, ok, u), n, ne)
      +nx = Cd.Exp.need(x, ok, u, gv)
      +w1 = add.rw(a, x)
      +w2 = Nat.add(4n, Exp.rw(e))
      +hpt = K.step.le(Out.w(pt), w2, Out.w(cd), Ins.w(d), Out.w(r), ins.le.loc.y(Ma.Op.put{}, n, Cd.Exp.ref(e, True{}, 1n+n), Exp.rw(e), 0, Cd.Word32.k{0}, cd, exp.ref.w(e, True{}, 1n+n)), ins.code.le(d, n, r))
      +hne = K.step.le(Out.w(ne), Exp.nw(e), Out.w(pt), Nat.add(w2, Ins.w(d)), Out.w(r), exp.need.le(e, True{}, 1n+n, pt), hpt)
      +hgv = K.step.le(Out.w(gv), w1, Out.w(ne), Nat.add(Exp.nw(e), Nat.add(w2, Ins.w(d))), Out.w(r), give.le.xy(Ma.Op.add{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(x, ok, u), Exp.rw(a), Exp.rw(x), n, ne,
          exp.ref.w(a, True{}, n), exp.ref.w(x, ok, u)), hne)
      +hnx = K.step.le(Out.w(nx), Exp.nw(x), Out.w(gv), Nat.add(w1, Nat.add(Exp.nw(e), Nat.add(w2, Ins.w(d)))), Out.w(r), exp.need.le(x, ok, u, gv), hgv)
      K.step.le(Out.w(Cd.Exp.need(a, True{}, n, nx)), Exp.nw(a), Out.w(nx), Nat.add(Exp.nw(x), Nat.add(w1, Nat.add(Exp.nw(e), Nat.add(w2, Ins.w(d))))), Out.w(r), exp.need.le(a, True{}, n, nx), hnx)
    case Nt.Ins.grow{+e, +d}:
      +cd = Cd.Ins.code(d, 1n+n, r)
      +gr = Cd.Grow.put(1, Cd.Exp.ref(e, False{}, n), n, 1n+n, cd)
      +hgr = K.step.le(Out.w(gr), 60n, Out.w(cd), Ins.w(d), Out.w(r), grow.put.le(1, Cd.Exp.ref(e, False{}, n), n, 1n+n, cd), ins.code.le(d, 1n+n, r))
      K.step.le(Out.w(Te2.need.of2(e, n, gr)), Exp.nw(e), Out.w(gr), Nat.add(60n, Ins.w(d)), Out.w(r), exp.need.le(e, False{}, n, gr), hgr)
    case Nt.Ins.flat_get{+e, +d}:
      +cd = Cd.Ins.code(d, 1n+n, r)
      +fg = Cd.Give(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, n, cd)
      +w = Nat.add(4n, Exp.rw(e))
      +hfg = K.step.le(Out.w(fg), w, Out.w(cd), Ins.w(d), Out.w(r), give.le.x(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, n), Exp.rw(e), n, cd, exp.ref.w(e, True{}, n)), ins.code.le(d, 1n+n, r))
      K.step.le(Out.w(Cd.Exp.need(e, True{}, n, fg)), Exp.nw(e), Out.w(fg), Nat.add(w, Ins.w(d)), Out.w(r), exp.need.le(e, True{}, n, fg), hfg)
    case Nt.Ins.flat_set{+a, +e, +d}:
      +u = Cd.Exp.next(a, True{}, n)
      +ok = Cd.Exp.ok2(a, True{}, n)
      +cd = Cd.Ins.code(d, n, r)
      +fs = Cd.Put(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(e, ok, u), 0n, cd)
      +p = Cd.Exp.need(e, ok, u, fs)
      +w = add.rw(a, e)
      +hfs = K.step.le(Out.w(fs), w, Out.w(cd), Ins.w(d), Out.w(r), ins.le.xy(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(e, ok, u), Exp.rw(a), Exp.rw(e), 0, Cd.Word32.k{0}, cd,
          exp.ref.w(a, True{}, n), exp.ref.w(e, ok, u)), ins.code.le(d, n, r))
      +hp = K.step.le(Out.w(p), Exp.nw(e), Out.w(fs), Nat.add(w, Ins.w(d)), Out.w(r), exp.need.le(e, ok, u, fs), hfs)
      K.step.le(Out.w(Cd.Exp.need(a, True{}, n, p)), Exp.nw(a), Out.w(p), Nat.add(Exp.nw(e), Nat.add(w, Ins.w(d))), Out.w(r), exp.need.le(a, True{}, n, p), hp)
    case Nt.Ins.flat_grow{+e, +d}:
      +cd = Cd.Ins.code(d, 1n+n, r)
      +gr = Cd.Grow.put(2, Cd.Exp.ref(e, False{}, n), n, 1n+n, cd)
      +hgr = K.step.le(Out.w(gr), 60n, Out.w(cd), Ins.w(d), Out.w(r), grow.put.le(2, Cd.Exp.ref(e, False{}, n), n, 1n+n, cd), ins.code.le(d, 1n+n, r))
      K.step.le(Out.w(Te2.need.of2(e, n, gr)), Exp.nw(e), Out.w(gr), Nat.add(60n, Ins.w(d)), Out.w(r), exp.need.le(e, False{}, n, gr), hgr)
    case Nt.Ins.jump{f, es}:
      jump.put.le(es, Cd.Word32.fn{f}, 0n, n, r)
    case Nt.Ins.goto{e, +es}:
      goto.put.le(es, e, Te2.k.of2(es), 0n, n, r)
    case Nt.Ins.ret{+e}:
      +pt = Te2.Put.return(e, n, r)
      K.step.le(Out.w(Cd.Exp.need(e, True{}, n, pt)), Exp.nw(e), Out.w(pt), Nat.add(4n, Exp.rw(e)), Out.w(r), exp.need.le(e, True{}, n, pt), ins.le.x(Ma.Op.return{}, Cd.Exp.ref(e, True{}, n), Exp.rw(e), 0, Cd.Word32.k{0}, r, exp.ref.w(e, True{}, n)))
    case Nt.Ins.trap{}:
      ins.le4(Ma.Op.host{}, 0, Cd.Word32.k{6}, r)

def Fun.w(f: Nt.Fun) -> Nat:
  match f:
    case Nt.Fun{_, _, c}:
      1n+Ins.w(c)

def fun.w.le(f: Nt.Fun) ->
  K.Yes(Nat.is_le(Body.len(Cd.Fun.body(f)), Fun.w(f))):
  match f:
    case Nt.Fun{+g, +n, +c}:
      +o = Te.code.Out(c, n)
      %Equal.sym(Nat, Body.len(Cd.Out.body(o, g, n)), 1n+Out.w(o), out.body.len(o, g, n)) :
        K.Yes(Nat.is_le(_, 1n+Ins.w(c)))
      %K.add.zero(Ins.w(c)) : K.Yes(Nat.is_le(Out.w(o), _))
      ins.code.le(c, n, Cd.Out{0, n, Nil{}})

def Funs.w(fs: List<&2, Nt.Fun>) -> Nat:
  match fs:
    case Nil{}:
      0n
    case Con{f, rest}:
      Nat.add(Fun.w(f), Funs.w(rest))

def funs.w.le(fs: List<&2, Nt.Fun>) ->
  K.Yes(Nat.is_le(Bodies.len(Ls.Funs.bodies(fs, Nil{})), Funs.w(fs))):
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      +t1 = Ls.Funs.bodies(rest, Nil{})
      %Equal.sym(Nat,
        Bodies.len(Con{Cd.Fun.body(f), t1}),
        Nat.add(Body.len(Cd.Fun.body(f)), Bodies.len(t1)),
        {\{Cd.Body: _ => _ => _ => _ => {==}; \{}} : @b2: Cd.Body -> {Bodies.len(Con{b2, t1}) == Nat.add(Body.len(b2), Bodies.len(t1)) : Nat}}(Cd.Fun.body(f))) :
        K.Yes(Nat.is_le(_, Nat.add(Fun.w(f), Funs.w(rest))))
      K.both.le(Body.len(Cd.Fun.body(f)), Bodies.len(t1), Fun.w(f), Funs.w(rest), fun.w.le(f), funs.w.le(rest))

def rt.len.le(+y: Rt.Layout) ->
  K.Yes(Nat.is_le(Bodies.len(Te2.bodies.of(y)), 50000n)):
  K.le.trans(
    Bodies.len(Te2.bodies.of(y)),
    Funs.w(Rt.Runtime.funs.of(y)),
    50000n,
    funs.w.le(Rt.Runtime.funs.of(y)),
    {==})
