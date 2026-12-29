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
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../Machine/impl.bend as Ma
import ../../Code/impl.bend as Cd
import ../../Link/spec.bend as Ls

# Length of linked bodies
# -----------------------

def Bodies.len(bs: List<&2, Cd.Body>) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{Cd.Body{_, _, _, ws}, rest}:
      Nat.add(List.length(&2, Cd.Word32, ws), Bodies.len(rest))

def Body.len(b: Cd.Body) -> Nat:
  match b:
    case Cd.Body{_, _, _, ws}:
      List.length(&2, Cd.Word32, ws)

def bodies.len.con(b: Cd.Body, +rest: List<&2, Cd.Body>) ->
  {Bodies.len(Con{b, rest}) == Nat.add(Body.len(b), Bodies.len(rest)) : Nat}:
  match b:
    case Cd.Body{_, _, _, _}:
      {==}

# Arithmetic helpers
# ------------------

def le.add.l(a: Nat, b: Nat, +c: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a, c), Nat.add(b, c)) == True{} : Bool}:
  match a b:
    case 0n +b0:
      %K.add.comm(c, b0) : {Nat.is_le(c, _) == True{} : Bool}
      K.le.add(c, b0)
    case 1n++p 0n:
      K.ff({Nat.is_le(1n+Nat.add(p, c), c) == True{} : Bool}, h)
    case 1n+p 1n+q:
      le.add.l(p, q, c, h)

def le.add.pair(+a1: Nat, +b1: Nat, +a2: Nat, +b2: Nat,
  h1: {Nat.is_le(a1, b1) == True{} : Bool}, h2: {Nat.is_le(a2, b2) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a1, a2), Nat.add(b1, b2)) == True{} : Bool}:
  K.le.trans(Nat.add(a1, a2), Nat.add(b1, a2), Nat.add(b1, b2),
    le.add.l(a1, b1, a2, h1), K.le.mono(b1, a2, b2, h2))

def le.add.r(+a: Nat, +b: Nat) -> {Nat.is_le(b, Nat.add(a, b)) == True{} : Bool}:
  %K.add.comm(b, a) : {Nat.is_le(b, _) == True{} : Bool}
  K.le.add(b, a)

def step.le(+x: Nat, +a: Nat, +y: Nat, +b: Nat, +c: Nat,
  hx: {Nat.is_le(x, Nat.add(a, y)) == True{} : Bool},
  hy: {Nat.is_le(y, Nat.add(b, c)) == True{} : Bool}) ->
  {Nat.is_le(x, Nat.add(Nat.add(a, b), c)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), K.add.assoc(a, b, c)) :
    {Nat.is_le(x, _) == True{} : Bool}
  K.le.trans(x, Nat.add(a, y), Nat.add(a, Nat.add(b, c)), hx, K.le.mono(a, y, Nat.add(b, c), hy))

def nat.rearr(+a: Nat, +b: Nat, +c: Nat, +d: Nat) ->
  {Nat.add(a, Nat.add(b, Nat.add(c, d))) == Nat.add(Nat.add(Nat.add(a, c), b), d) : Nat}:
  %Equal.sym(Nat, Nat.add(Nat.add(Nat.add(a, c), b), d), Nat.add(Nat.add(a, c), Nat.add(b, d)), K.add.assoc(Nat.add(a, c), b, d)) :
    {Nat.add(a, Nat.add(b, Nat.add(c, d))) == _ : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(a, c), Nat.add(b, d)), Nat.add(a, Nat.add(c, Nat.add(b, d))), K.add.assoc(a, c, Nat.add(b, d))) :
    {Nat.add(a, Nat.add(b, Nat.add(c, d))) == _ : Nat}
  Equal.cong(Nat, Nat, n => Nat.add(a, n), Nat.add(b, Nat.add(c, d)), Nat.add(c, Nat.add(b, d)), K.add.swap(c, b, d))

# Exact word count of instructions
# --------------------------------

def Ref.w(r: Cd.Ref) -> Nat:
  match r:
    case Cd.Ref.const{_, _}:
      2n
    case _:
      0n

def Instr.w(i: Cd.Instr) -> Nat:
  match i:
    case Cd.Instr{_, x, y, _, _}:
      Nat.add(4n, Nat.add(Ref.w(x), Ref.w(y)))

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
  {List.length(&2, Cd.Word32, Cd.Mode.words(Cd.Ref.mode(r, at), tail)) == Nat.add(Ref.w(r), List.length(&2, Cd.Word32, tail)) : Nat}:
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

def modes.instr.len(m: Cd.Mode, l: Cd.Mode, +o: U32, +e: U32, +d: Cd.Word32, +tail: List<&2, Cd.Word32>) ->
  {List.length(&2, Cd.Word32, Cd.Modes.instr(m, l, o, e, d, tail)) == Nat.add(4n, List.length(&2, Cd.Word32, tail)) : Nat}:
  match m l:
    case Cd.Mode{_, _, _, _} Cd.Mode{_, _, _, _}:
      {==}

def instrs.words.len(xs: List<&2, Cd.Instr>, +at: U32, +ks: List<&2, Cd.Word32>) ->
  {List.length(&2, Cd.Word32, Cd.Instrs.words(xs, at, ks)) == Nat.add(Instrs.w(xs), List.length(&2, Cd.Word32, ks)) : Nat}:
  match xs:
    case Nil{}:
      Equal.trans(Nat,
        List.length(&2, Cd.Word32, List.reverse.go(&2, Cd.Word32, ks, Nil{})),
        Nat.add(List.length(&2, Cd.Word32, ks), 0n),
        List.length(&2, Cd.Word32, ks),
        K.rev.len(Cd.Word32, ks, Nil{}),
        K.add.zero(List.length(&2, Cd.Word32, ks)))
    case Con{Cd.Instr{+o, +x, +y, +e, +d}, +rest}:
      +m = Cd.Ref.mode(x, at)
      +a2 = U32.add(at, Cd.Mode.size(m))
      +l = Cd.Ref.mode(y, a2)
      +at2 = U32.sub(U32.add(a2, Cd.Mode.size(l)), 4)
      +ms = Cd.Mode.words(m, Cd.Mode.words(l, Nil{}))
      +ks2 = List.reverse.go(&2, Cd.Word32, ms, ks)
      +tail = Cd.Instrs.words(rest, at2, ks2)
      +ems : {List.length(&2, Cd.Word32, ms) == Nat.add(Ref.w(x), Ref.w(y)) : Nat} =
        Equal.trans(Nat,
          List.length(&2, Cd.Word32, ms),
          Nat.add(Ref.w(x), List.length(&2, Cd.Word32, Cd.Mode.words(l, Nil{}))),
          Nat.add(Ref.w(x), Ref.w(y)),
          mode.words.len(x, at, Cd.Mode.words(l, Nil{})),
          Equal.cong(Nat, Nat, n => Nat.add(Ref.w(x), n),
            List.length(&2, Cd.Word32, Cd.Mode.words(l, Nil{})), Ref.w(y),
            Equal.trans(Nat,
              List.length(&2, Cd.Word32, Cd.Mode.words(l, Nil{})),
              Nat.add(Ref.w(y), 0n), Ref.w(y),
              mode.words.len(y, a2, Nil{}),
              K.add.zero(Ref.w(y)))))
      +eks2 : {List.length(&2, Cd.Word32, ks2) == Nat.add(Nat.add(Ref.w(x), Ref.w(y)), List.length(&2, Cd.Word32, ks)) : Nat} =
        Equal.trans(Nat,
          List.length(&2, Cd.Word32, ks2),
          Nat.add(List.length(&2, Cd.Word32, ms), List.length(&2, Cd.Word32, ks)),
          Nat.add(Nat.add(Ref.w(x), Ref.w(y)), List.length(&2, Cd.Word32, ks)),
          K.rev.len(Cd.Word32, ms, ks),
          Equal.cong(Nat, Nat, n => Nat.add(n, List.length(&2, Cd.Word32, ks)),
            List.length(&2, Cd.Word32, ms), Nat.add(Ref.w(x), Ref.w(y)), ems))
      +etail : {List.length(&2, Cd.Word32, tail) == Nat.add(Instrs.w(rest), Nat.add(Nat.add(Ref.w(x), Ref.w(y)), List.length(&2, Cd.Word32, ks))) : Nat} =
        Equal.trans(Nat,
          List.length(&2, Cd.Word32, tail),
          Nat.add(Instrs.w(rest), List.length(&2, Cd.Word32, ks2)),
          Nat.add(Instrs.w(rest), Nat.add(Nat.add(Ref.w(x), Ref.w(y)), List.length(&2, Cd.Word32, ks))),
          instrs.words.len(rest, at2, ks2),
          Equal.cong(Nat, Nat, n => Nat.add(Instrs.w(rest), n),
            List.length(&2, Cd.Word32, ks2),
            Nat.add(Nat.add(Ref.w(x), Ref.w(y)), List.length(&2, Cd.Word32, ks)), eks2))
      Equal.trans(Nat,
        List.length(&2, Cd.Word32, Cd.Modes.instr(m, l, Ma.Op.number(o), e, d, tail)),
        Nat.add(4n, List.length(&2, Cd.Word32, tail)),
        Nat.add(Nat.add(Nat.add(4n, Nat.add(Ref.w(x), Ref.w(y))), Instrs.w(rest)), List.length(&2, Cd.Word32, ks)),
        modes.instr.len(m, l, Ma.Op.number(o), e, d, tail),
        Equal.trans(Nat,
          Nat.add(4n, List.length(&2, Cd.Word32, tail)),
          Nat.add(4n, Nat.add(Instrs.w(rest), Nat.add(Nat.add(Ref.w(x), Ref.w(y)), List.length(&2, Cd.Word32, ks)))),
          Nat.add(Nat.add(Nat.add(4n, Nat.add(Ref.w(x), Ref.w(y))), Instrs.w(rest)), List.length(&2, Cd.Word32, ks)),
          Equal.cong(Nat, Nat, n => Nat.add(4n, n),
            List.length(&2, Cd.Word32, tail),
            Nat.add(Instrs.w(rest), Nat.add(Nat.add(Ref.w(x), Ref.w(y)), List.length(&2, Cd.Word32, ks))), etail),
          nat.rearr(4n, Instrs.w(rest), Nat.add(Ref.w(x), Ref.w(y)), List.length(&2, Cd.Word32, ks))))

def out.body.len(o: Cd.Out, +g: Nt.Fn, +k: Nat) ->
  {Body.len(Cd.Out.body(o, g, k)) == 1n+Out.w(o) : Nat}:
  match o:
    case Cd.Out{+n, _, +xs}:
      Equal.cong(Nat, Nat, m => 1n+m,
        List.length(&2, Cd.Word32, Cd.Instrs.words(xs, U32.shln(n, 2n), Nil{})),
        Instrs.w(xs),
        Equal.trans(Nat,
          List.length(&2, Cd.Word32, Cd.Instrs.words(xs, U32.shln(n, 2n), Nil{})),
          Nat.add(Instrs.w(xs), 0n),
          Instrs.w(xs),
          instrs.words.len(xs, U32.shln(n, 2n), Nil{}),
          K.add.zero(Instrs.w(xs))))

# Operand constant-word weight
# ----------------------------

def Exp.rw(e: Nt.Exp) -> Nat:
  match e:
    case Nt.Exp.imm{_}:
      2n
    case _:
      0n

def ref.w.le(r: Cd.Ref) -> {Nat.is_le(Ref.w(r), 2n) == True{} : Bool}:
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

def load.ref.w(b: Bool, x: Nt.Exp, +i: Nat, +t: Nat) ->
  {Ref.w(Maybe.default(&2, Cd.Ref, Cd.Load.ref(b, x, i), Cd.Ref.local{t})) == 0n : Nat}:
  match b x:
    case True{} Nt.Exp.loc{_}:
      {==}
    case True{} Nt.Exp.imm{_}:
      {==}
    case True{} Nt.Exp.reg{_}:
      {==}
    case True{} Nt.Exp.load{_, _}:
      {==}
    case True{} Nt.Exp.field{_, _, _}:
      {==}
    case True{} Nt.Exp.byte{_, _}:
      {==}
    case True{} Nt.Exp.op{_, _, _}:
      {==}
    case True{} Nt.Exp.if{_, _, _, _, _}:
      {==}
    case False{} _:
      {==}

def exp.ref.w(e: Nt.Exp, +ok: Bool, +t: Nat) ->
  {Nat.is_le(Ref.w(Cd.Exp.ref(e, ok, t)), Exp.rw(e)) == True{} : Bool}:
  match e:
    case Nt.Exp.loc{_}:
      {==}
    case Nt.Exp.imm{+w}:
      ref.w.le(Cd.Wd.ref(w))
    case Nt.Exp.reg{_}:
      {==}
    case Nt.Exp.load{x, +i}:
      %Equal.sym(Nat, Ref.w(Maybe.default(&2, Cd.Ref, Cd.Load.ref(ok && Nat.is_lt(i, 1000n), x, i), Cd.Ref.local{t})), 0n,
        load.ref.w(ok && Nat.is_lt(i, 1000n), x, i, t)) :
        {Nat.is_le(_, 0n) == True{} : Bool}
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
  hx: {Nat.is_le(Ref.w(x), wx) == True{} : Bool}, hy: {Nat.is_le(Ref.w(y), wy) == True{} : Bool}) ->
  {Nat.is_le(Out.w(Cd.Out.ins(r, Cd.Instr{o, x, y, e, d})), Nat.add(Nat.add(4n, Nat.add(wx, wy)), Out.w(r))) == True{} : Bool}:
  +i : Cd.Instr = Cd.Instr{o, x, y, e, d}
  %Equal.sym(Nat, Out.w(Cd.Out.ins(r, i)), Nat.add(Instr.w(i), Out.w(r)), out.ins.w(r, i)) :
    {Nat.is_le(_, Nat.add(Nat.add(4n, Nat.add(wx, wy)), Out.w(r))) == True{} : Bool}
  le.add.l(Instr.w(i), Nat.add(4n, Nat.add(wx, wy)), Out.w(r),
    K.le.mono(4n, Nat.add(Ref.w(x), Ref.w(y)), Nat.add(wx, wy), le.add.pair(Ref.w(x), wx, Ref.w(y), wy, hx, hy)))

def ins.le.x(+o: Ma.Op, +x: Cd.Ref, +wx: Nat, +e: U32, +d: Cd.Word32, +r: Cd.Out,
  hx: {Nat.is_le(Ref.w(x), wx) == True{} : Bool}) ->
  {Nat.is_le(Out.w(Cd.Out.ins(r, Cd.Instr{o, x, Cd.Ref.any{}, e, d})), Nat.add(Nat.add(4n, wx), Out.w(r))) == True{} : Bool}:
  +i : Cd.Instr = Cd.Instr{o, x, Cd.Ref.any{}, e, d}
  %Equal.sym(Nat, Out.w(Cd.Out.ins(r, i)), Nat.add(Instr.w(i), Out.w(r)), out.ins.w(r, i)) :
    {Nat.is_le(_, Nat.add(Nat.add(4n, wx), Out.w(r))) == True{} : Bool}
  le.add.l(Instr.w(i), Nat.add(4n, wx), Out.w(r),
    K.le.mono(4n, Nat.add(Ref.w(x), 0n), wx,
      (%Equal.sym(Nat, Nat.add(Ref.w(x), 0n), Ref.w(x), K.add.zero(Ref.w(x))) : {Nat.is_le(_, wx) == True{} : Bool}; hx)))

def ins.le.y(+o: Ma.Op, +y: Cd.Ref, +wy: Nat, +e: U32, +d: Cd.Word32, +r: Cd.Out,
  hy: {Nat.is_le(Ref.w(y), wy) == True{} : Bool}) ->
  {Nat.is_le(Out.w(Cd.Out.ins(r, Cd.Instr{o, Cd.Ref.any{}, y, e, d})), Nat.add(Nat.add(4n, wy), Out.w(r))) == True{} : Bool}:
  +i : Cd.Instr = Cd.Instr{o, Cd.Ref.any{}, y, e, d}
  %Equal.sym(Nat, Out.w(Cd.Out.ins(r, i)), Nat.add(Instr.w(i), Out.w(r)), out.ins.w(r, i)) :
    {Nat.is_le(_, Nat.add(Nat.add(4n, wy), Out.w(r))) == True{} : Bool}
  le.add.l(Instr.w(i), Nat.add(4n, wy), Out.w(r), K.le.mono(4n, Ref.w(y), wy, hy))

def ins.le.loc.y(+o: Ma.Op, +j: Nat, +y: Cd.Ref, +wy: Nat, +e: U32, +d: Cd.Word32, +r: Cd.Out,
  hy: {Nat.is_le(Ref.w(y), wy) == True{} : Bool}) ->
  {Nat.is_le(Out.w(Cd.Out.ins(r, Cd.Instr{o, Cd.Ref.local{j}, y, e, d})), Nat.add(Nat.add(4n, wy), Out.w(r))) == True{} : Bool}:
  +i : Cd.Instr = Cd.Instr{o, Cd.Ref.local{j}, y, e, d}
  %Equal.sym(Nat, Out.w(Cd.Out.ins(r, i)), Nat.add(Instr.w(i), Out.w(r)), out.ins.w(r, i)) :
    {Nat.is_le(_, Nat.add(Nat.add(4n, wy), Out.w(r))) == True{} : Bool}
  le.add.l(Instr.w(i), Nat.add(4n, wy), Out.w(r), K.le.mono(4n, Ref.w(y), wy, hy))

def ins.le.reg.y(+o: Ma.Op, +j: U32, +y: Cd.Ref, +wy: Nat, +e: U32, +d: Cd.Word32, +r: Cd.Out,
  hy: {Nat.is_le(Ref.w(y), wy) == True{} : Bool}) ->
  {Nat.is_le(Out.w(Cd.Out.ins(r, Cd.Instr{o, Cd.Ref.reg{j}, y, e, d})), Nat.add(Nat.add(4n, wy), Out.w(r))) == True{} : Bool}:
  +i : Cd.Instr = Cd.Instr{o, Cd.Ref.reg{j}, y, e, d}
  %Equal.sym(Nat, Out.w(Cd.Out.ins(r, i)), Nat.add(Instr.w(i), Out.w(r)), out.ins.w(r, i)) :
    {Nat.is_le(_, Nat.add(Nat.add(4n, wy), Out.w(r))) == True{} : Bool}
  le.add.l(Instr.w(i), Nat.add(4n, wy), Out.w(r), K.le.mono(4n, Ref.w(y), wy, hy))

def ins.le.xc(+o: Ma.Op, +x: Cd.Ref, +wx: Nat, +lo: Cd.Word32, +hi: Cd.Word32, +e: U32, +d: Cd.Word32, +r: Cd.Out,
  hx: {Nat.is_le(Ref.w(x), wx) == True{} : Bool}) ->
  {Nat.is_le(Out.w(Cd.Out.ins(r, Cd.Instr{o, x, Cd.Ref.const{lo, hi}, e, d})), Nat.add(Nat.add(6n, wx), Out.w(r))) == True{} : Bool}:
  +i : Cd.Instr = Cd.Instr{o, x, Cd.Ref.const{lo, hi}, e, d}
  %Equal.sym(Nat, Out.w(Cd.Out.ins(r, i)), Nat.add(Instr.w(i), Out.w(r)), out.ins.w(r, i)) :
    {Nat.is_le(_, Nat.add(Nat.add(6n, wx), Out.w(r))) == True{} : Bool}
  %K.add.comm(wx, 2n) : {Nat.is_le(Nat.add(Instr.w(i), Out.w(r)), Nat.add(Nat.add(4n, _), Out.w(r))) == True{} : Bool}
  le.add.l(Instr.w(i), Nat.add(4n, Nat.add(wx, 2n)), Out.w(r),
    K.le.mono(4n, Nat.add(Ref.w(x), 2n), Nat.add(wx, 2n), le.add.l(Ref.w(x), wx, 2n, hx)))

def ins.le4(+o: Ma.Op, +e: U32, +d: Cd.Word32, +r: Cd.Out) ->
  {Nat.is_le(Out.w(Cd.Out.ins(r, Cd.Instr{o, Cd.Ref.any{}, Cd.Ref.any{}, e, d})), Nat.add(4n, Out.w(r))) == True{} : Bool}:
  +i : Cd.Instr = Cd.Instr{o, Cd.Ref.any{}, Cd.Ref.any{}, e, d}
  %Equal.sym(Nat, Out.w(Cd.Out.ins(r, i)), Nat.add(4n, Out.w(r)), out.ins.w(r, i)) :
    {Nat.is_le(_, Nat.add(4n, Out.w(r))) == True{} : Bool}
  K.le.refl(Nat.add(4n, Out.w(r)))

def give.le.xy(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +wx: Nat, +wy: Nat, +d: Nat, +r: Cd.Out,
  hx: {Nat.is_le(Ref.w(x), wx) == True{} : Bool}, hy: {Nat.is_le(Ref.w(y), wy) == True{} : Bool}) ->
  {Nat.is_le(Out.w(Cd.Give(o, x, y, d, r)), Nat.add(Nat.add(4n, Nat.add(wx, wy)), Out.w(r))) == True{} : Bool}:
  %Equal.sym(Nat, Out.w(Cd.Give(o, x, y, d, r)), Out.w(Cd.Put(o, x, y, d, r)), out.uses.w(Cd.Put(o, x, y, d, r), d)) :
    {Nat.is_le(_, Nat.add(Nat.add(4n, Nat.add(wx, wy)), Out.w(r))) == True{} : Bool}
  ins.le.xy(o, x, y, wx, wy, 0, Cd.Word32.k{U32.from_nat(d)}, r, hx, hy)

def give.le.x(+o: Ma.Op, +x: Cd.Ref, +wx: Nat, +d: Nat, +r: Cd.Out,
  hx: {Nat.is_le(Ref.w(x), wx) == True{} : Bool}) ->
  {Nat.is_le(Out.w(Cd.Give(o, x, Cd.Ref.any{}, d, r)), Nat.add(Nat.add(4n, wx), Out.w(r))) == True{} : Bool}:
  %Equal.sym(Nat, Out.w(Cd.Give(o, x, Cd.Ref.any{}, d, r)), Out.w(Cd.Put(o, x, Cd.Ref.any{}, d, r)), out.uses.w(Cd.Put(o, x, Cd.Ref.any{}, d, r), d)) :
    {Nat.is_le(_, Nat.add(Nat.add(4n, wx), Out.w(r))) == True{} : Bool}
  ins.le.x(o, x, wx, 0, Cd.Word32.k{U32.from_nat(d)}, r, hx)

def give.le.xc(+o: Ma.Op, +x: Cd.Ref, +wx: Nat, +lo: Cd.Word32, +hi: Cd.Word32, +d: Nat, +r: Cd.Out,
  hx: {Nat.is_le(Ref.w(x), wx) == True{} : Bool}) ->
  {Nat.is_le(Out.w(Cd.Give(o, x, Cd.Ref.const{lo, hi}, d, r)), Nat.add(Nat.add(6n, wx), Out.w(r))) == True{} : Bool}:
  %Equal.sym(Nat, Out.w(Cd.Give(o, x, Cd.Ref.const{lo, hi}, d, r)), Out.w(Cd.Put(o, x, Cd.Ref.const{lo, hi}, d, r)), out.uses.w(Cd.Put(o, x, Cd.Ref.const{lo, hi}, d, r), d)) :
    {Nat.is_le(_, Nat.add(Nat.add(6n, wx), Out.w(r))) == True{} : Bool}
  ins.le.xc(o, x, wx, lo, hi, 0, Cd.Word32.k{U32.from_nat(d)}, r, hx)

def give.loc.le4(+o: Ma.Op, +j: Nat, +d: Nat, +r: Cd.Out) ->
  {Nat.is_le(Out.w(Cd.Give(o, Cd.Ref.local{j}, Cd.Ref.any{}, d, r)), Nat.add(4n, Out.w(r))) == True{} : Bool}:
  give.le.x(o, Cd.Ref.local{j}, 0n, d, r, {==})

def give.reg.le4(+o: Ma.Op, +j: U32, +d: Nat, +r: Cd.Out) ->
  {Nat.is_le(Out.w(Cd.Give(o, Cd.Ref.reg{j}, Cd.Ref.any{}, d, r)), Nat.add(4n, Out.w(r))) == True{} : Bool}:
  give.le.x(o, Cd.Ref.reg{j}, 0n, d, r, {==})

def go.le4(+k: U32, +r: Cd.Out) ->
  {Nat.is_le(Out.w(Cd.Go(k, r)), Nat.add(4n, Out.w(r))) == True{} : Bool}:
  ins.le4(Ma.Op.go{}, 0, Cd.Far(k, r), r)

# Tests, Ops, Fields, Grow
# ------------------------

def Steps.w(ss: List<&2, Cd.Step>) -> Nat:
  match ss:
    case Nil{}:
      0n
    case Con{Cd.Step.need{_, x, y}, rest}:
      Nat.add(Nat.add(4n, Nat.add(Ref.w(x), Ref.w(y))), Steps.w(rest))
    case Con{Cd.Step.hit{_, x, y}, rest}:
      Nat.add(Nat.add(4n, Nat.add(Ref.w(x), Ref.w(y))), Steps.w(rest))

def steps.put.w(ss: List<&2, Cd.Step>, +h: U32, +k: U32, +r: Cd.Out) ->
  {Out.w(Cd.Steps.put(ss, h, k, r)) == Nat.add(Steps.w(ss), Out.w(r)) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{Cd.Step.need{+o, +x, +y}, +rest}:
      +p = Cd.Steps.put(rest, h, k, r)
      +i : Cd.Instr = Cd.Instr{o, x, y, 0, Cd.Far(k, p)}
      Equal.trans(Nat, Out.w(Cd.Out.ins(p, i)), Nat.add(Instr.w(i), Out.w(p)),
        Nat.add(Nat.add(Instr.w(i), Steps.w(rest)), Out.w(r)),
        out.ins.w(p, i),
        Equal.trans(Nat, Nat.add(Instr.w(i), Out.w(p)), Nat.add(Instr.w(i), Nat.add(Steps.w(rest), Out.w(r))),
          Nat.add(Nat.add(Instr.w(i), Steps.w(rest)), Out.w(r)),
          Equal.cong(Nat, Nat, n => Nat.add(Instr.w(i), n), Out.w(p), Nat.add(Steps.w(rest), Out.w(r)), steps.put.w(rest, h, k, r)),
          Equal.sym(Nat, Nat.add(Nat.add(Instr.w(i), Steps.w(rest)), Out.w(r)), Nat.add(Instr.w(i), Nat.add(Steps.w(rest), Out.w(r))), K.add.assoc(Instr.w(i), Steps.w(rest), Out.w(r)))))
    case Con{Cd.Step.hit{+o, +x, +y}, +rest}:
      +p = Cd.Steps.put(rest, h, k, r)
      +i : Cd.Instr = Cd.Instr{Ma.Op.no{o}, x, y, 0, Cd.Far(h, p)}
      Equal.trans(Nat, Out.w(Cd.Out.ins(p, i)), Nat.add(Instr.w(i), Out.w(p)),
        Nat.add(Nat.add(Instr.w(i), Steps.w(rest)), Out.w(r)),
        out.ins.w(p, i),
        Equal.trans(Nat, Nat.add(Instr.w(i), Out.w(p)), Nat.add(Instr.w(i), Nat.add(Steps.w(rest), Out.w(r))),
          Nat.add(Nat.add(Instr.w(i), Steps.w(rest)), Out.w(r)),
          Equal.cong(Nat, Nat, n => Nat.add(Instr.w(i), n), Out.w(p), Nat.add(Steps.w(rest), Out.w(r)), steps.put.w(rest, h, k, r)),
          Equal.sym(Nat, Nat.add(Nat.add(Instr.w(i), Steps.w(rest)), Out.w(r)), Nat.add(Instr.w(i), Nat.add(Steps.w(rest), Out.w(r))), K.add.assoc(Instr.w(i), Steps.w(rest), Out.w(r)))))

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

def step.w.xy(+x: Cd.Ref, +y: Cd.Ref, +wx: Nat, +wy: Nat,
  hx: {Nat.is_le(Ref.w(x), wx) == True{} : Bool}, hy: {Nat.is_le(Ref.w(y), wy) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.add(4n, Nat.add(Ref.w(x), Ref.w(y))), 0n), Nat.add(4n, Nat.add(wx, wy))) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(Nat.add(4n, Nat.add(Ref.w(x), Ref.w(y))), 0n), Nat.add(4n, Nat.add(Ref.w(x), Ref.w(y))), K.add.zero(Nat.add(4n, Nat.add(Ref.w(x), Ref.w(y))))) :
    {Nat.is_le(_, Nat.add(4n, Nat.add(wx, wy))) == True{} : Bool}
  K.le.mono(4n, Nat.add(Ref.w(x), Ref.w(y)), Nat.add(wx, wy), le.add.pair(Ref.w(x), wx, Ref.w(y), wy, hx, hy))

def step.w.xc(+x: Cd.Ref, +wx: Nat, hx: {Nat.is_le(Ref.w(x), wx) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), 0n), Nat.add(6n, wx)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), 0n), Nat.add(4n, Nat.add(Ref.w(x), 2n)), K.add.zero(Nat.add(4n, Nat.add(Ref.w(x), 2n)))) :
    {Nat.is_le(_, Nat.add(6n, wx)) == True{} : Bool}
  %K.add.comm(wx, 2n) : {Nat.is_le(Nat.add(4n, Nat.add(Ref.w(x), 2n)), Nat.add(4n, _)) == True{} : Bool}
  K.le.mono(4n, Nat.add(Ref.w(x), 2n), Nat.add(wx, 2n), le.add.l(Ref.w(x), wx, 2n, hx))

def step.w.xc2(+x: Cd.Ref, +wx: Nat, +hx: {Nat.is_le(Ref.w(x), wx) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), 0n)), Nat.add(12n, Nat.add(wx, wx))) == True{} : Bool}:
  +s1 = Nat.add(4n, Nat.add(Ref.w(x), 2n))
  +s2 = Nat.add(s1, 0n)
  +h1 : {Nat.is_le(s1, Nat.add(6n, wx)) == True{} : Bool} =
    (%K.add.comm(wx, 2n) : {Nat.is_le(s1, Nat.add(4n, _)) == True{} : Bool};
      K.le.mono(4n, Nat.add(Ref.w(x), 2n), Nat.add(wx, 2n), le.add.l(Ref.w(x), wx, 2n, hx)))
  +h2 : {Nat.is_le(s2, Nat.add(6n, wx)) == True{} : Bool} = step.w.xc(x, wx, hx)
  +hsum : {Nat.is_le(Nat.add(s1, s2), Nat.add(Nat.add(6n, wx), Nat.add(6n, wx))) == True{} : Bool} =
    le.add.pair(s1, Nat.add(6n, wx), s2, Nat.add(6n, wx), h1, h2)
  %Equal.trans(Nat, Nat.add(Nat.add(6n, wx), Nat.add(6n, wx)), Nat.add(6n, Nat.add(wx, Nat.add(6n, wx))), Nat.add(12n, Nat.add(wx, wx)),
      K.add.assoc(6n, wx, Nat.add(6n, wx)),
      Equal.trans(Nat, Nat.add(6n, Nat.add(wx, Nat.add(6n, wx))), Nat.add(6n, Nat.add(6n, Nat.add(wx, wx))), Nat.add(12n, Nat.add(wx, wx)),
        Equal.cong(Nat, Nat, n => Nat.add(6n, n), Nat.add(wx, Nat.add(6n, wx)), Nat.add(6n, Nat.add(wx, wx)), K.add.swap(6n, wx, wx)),
        Equal.sym(Nat, Nat.add(12n, Nat.add(wx, wx)), Nat.add(6n, Nat.add(6n, Nat.add(wx, wx))), K.add.assoc(6n, 6n, Nat.add(wx, wx))))) :
    {Nat.is_le(Nat.add(s1, s2), _) == True{} : Bool}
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
  {Steps.w(Cd.Count.is(n, x)) == Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), 0n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      pick.steps.w(Nat.is_lt(p, 15n),
        Cd.Step.need{Ma.Op.high{}, x, Cd.Const(47, U32.or(32, U32.from_nat(1n+p)))},
        Cd.Step.need{Ma.Op.lt{}, x, Cd.Zero()},
        Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), 0n), {==}, {==})

def cell.is.w(n: Nat, +k: List<&2, Word(8n)>, +x: Cd.Ref) ->
  {Steps.w(Cd.Cell.is(n, k, x)) == Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), 0n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      pick.steps.w(Nat.is_lt(p, 15n),
        Cd.Step.need{Ma.Op.high{}, x, Cd.Ref.const{Cd.Word32.k{4294967215}, Cd.Word32.high{k, U32.or(32, U32.from_nat(1n+p))}}},
        Cd.Step.need{Ma.Op.lt{}, x, Cd.Zero()},
        Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), 0n), {==}, {==})

def special.ctor.w(s: Nt.Special, +k: List<&2, Word(8n)>, +x: Cd.Ref, +wx: Nat,
  +hx: {Nat.is_le(Ref.w(x), wx) == True{} : Bool}) ->
  {Nat.is_le(Steps.w(Cd.Steps.join(Cd.Special.is(s, x), [Cd.Step.need{Ma.Op.kind{}, x, Cd.Label(k)}])),
    Bool.pick(Nat, Cd.Special.is_none(s), Nat.add(6n, wx), Nat.add(12n, Nat.add(wx, wx)))) == True{} : Bool}:
  match s:
    case Nt.Special.none{}:
      step.w.xc(x, wx, hx)
    case Nt.Special.zero{}:
      step.w.xc2(x, wx, hx)
    case Nt.Special.succ{}:
      step.w.xc2(x, wx, hx)
    case Nt.Special.wnil{}:
      step.w.xc2(x, wx, hx)
    case Nt.Special.wcon{}:
      step.w.xc2(x, wx, hx)
    case Nt.Special.u32{}:
      step.w.xc2(x, wx, hx)

def fields.step.w(b: Bool, +x: Cd.Ref, +rest: List<&2, Cd.Step>) ->
  {Steps.w(Con{Bool.pick(Cd.Step, b, Cd.Step.hit{Ma.Op.kind{}, x, Cd.Packed()}, Cd.Step.need{Ma.Op.no{Ma.Op.kind{}}, x, Cd.Packed()}), rest}) == Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), Steps.w(rest)) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def fields.is.w.one(+s: Nt.Special, +n: Nat, +x: Cd.Ref, +wx: Nat,
  +hx: {Nat.is_le(Ref.w(x), wx) == True{} : Bool}) ->
  {Nat.is_le(Steps.w(Con{Bool.pick(Cd.Step, Nat.is_eq(Cd.Special.count(s), n), Cd.Step.hit{Ma.Op.kind{}, x, Cd.Packed()}, Cd.Step.need{Ma.Op.no{Ma.Op.kind{}}, x, Cd.Packed()}), Cd.Count.is(n, x)}),
    Nat.add(12n, Nat.add(wx, wx))) == True{} : Bool}:
  %Equal.sym(Nat,
    Steps.w(Con{Bool.pick(Cd.Step, Nat.is_eq(Cd.Special.count(s), n), Cd.Step.hit{Ma.Op.kind{}, x, Cd.Packed()}, Cd.Step.need{Ma.Op.no{Ma.Op.kind{}}, x, Cd.Packed()}), Cd.Count.is(n, x)}),
    Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), Steps.w(Cd.Count.is(n, x))),
    fields.step.w(Nat.is_eq(Cd.Special.count(s), n), x, Cd.Count.is(n, x))) :
    {Nat.is_le(_, Nat.add(12n, Nat.add(wx, wx))) == True{} : Bool}
  %Equal.sym(Nat, Steps.w(Cd.Count.is(n, x)), Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), 0n), count.is.w(n, x)) :
    {Nat.is_le(Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), _), Nat.add(12n, Nat.add(wx, wx))) == True{} : Bool}
  step.w.xc2(x, wx, hx)

def fields.is.w(s: Nt.Special, +n: Nat, +x: Cd.Ref, +wx: Nat,
  +hx: {Nat.is_le(Ref.w(x), wx) == True{} : Bool}) ->
  {Nat.is_le(Steps.w(Cd.Fields.is(s, n, x)),
    Bool.pick(Nat, Cd.Special.is_none(s), Nat.add(6n, wx), Nat.add(12n, Nat.add(wx, wx)))) == True{} : Bool}:
  match s:
    case Nt.Special.none{}:
      %Equal.sym(Nat, Steps.w(Cd.Count.is(n, x)), Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), 0n), count.is.w(n, x)) :
        {Nat.is_le(_, Nat.add(6n, wx)) == True{} : Bool}
      step.w.xc(x, wx, hx)
    case Nt.Special.zero{}:
      fields.is.w.one(Nt.Special.zero{}, n, x, wx, hx)
    case Nt.Special.succ{}:
      fields.is.w.one(Nt.Special.succ{}, n, x, wx, hx)
    case Nt.Special.wnil{}:
      fields.is.w.one(Nt.Special.wnil{}, n, x, wx, hx)
    case Nt.Special.wcon{}:
      fields.is.w.one(Nt.Special.wcon{}, n, x, wx, hx)
    case Nt.Special.u32{}:
      fields.is.w.one(Nt.Special.u32{}, n, x, wx, hx)

def step.w.xc.le2(+x: Cd.Ref, +wx: Nat, +hx: {Nat.is_le(Ref.w(x), wx) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), 0n), Nat.add(12n, Nat.add(wx, wx))) == True{} : Bool}:
  K.le.trans(Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), 0n), Nat.add(6n, wx), Nat.add(12n, Nat.add(wx, wx)),
    step.w.xc(x, wx, hx), le.add.pair(6n, 12n, wx, Nat.add(wx, wx), {==}, K.le.add(wx, wx)))

def exact.is.w.go(s: Nt.Special, b: Bool, +n: Nat, +k: List<&2, Word(8n)>, +x: Cd.Ref, +wx: Nat,
  +hx: {Nat.is_le(Ref.w(x), wx) == True{} : Bool}) ->
  {Nat.is_le(Steps.w(Cd.Steps.join(Bool.pick(List<&2, Cd.Step>, b, Cd.Special.is(s, x), Nil{}), Cd.Cell.is(n, k, x))),
    Bool.pick(Nat, Cd.Special.is_none(s), Nat.add(6n, wx), Nat.add(12n, Nat.add(wx, wx)))) == True{} : Bool}:
  match s b:
    case Nt.Special.none{} True{}:
      %Equal.sym(Nat, Steps.w(Cd.Cell.is(n, k, x)), Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), 0n), cell.is.w(n, k, x)) :
        {Nat.is_le(_, Nat.add(6n, wx)) == True{} : Bool}
      step.w.xc(x, wx, hx)
    case Nt.Special.none{} False{}:
      %Equal.sym(Nat, Steps.w(Cd.Cell.is(n, k, x)), Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), 0n), cell.is.w(n, k, x)) :
        {Nat.is_le(_, Nat.add(6n, wx)) == True{} : Bool}
      step.w.xc(x, wx, hx)
    case Nt.Special.zero{} True{}:
      %Equal.sym(Nat, Steps.w(Cd.Cell.is(n, k, x)), Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), 0n), cell.is.w(n, k, x)) :
        {Nat.is_le(Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), _), Nat.add(12n, Nat.add(wx, wx))) == True{} : Bool}
      step.w.xc2(x, wx, hx)
    case Nt.Special.zero{} False{}:
      %Equal.sym(Nat, Steps.w(Cd.Cell.is(n, k, x)), Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), 0n), cell.is.w(n, k, x)) :
        {Nat.is_le(_, Nat.add(12n, Nat.add(wx, wx))) == True{} : Bool}
      step.w.xc.le2(x, wx, hx)
    case Nt.Special.succ{} True{}:
      %Equal.sym(Nat, Steps.w(Cd.Cell.is(n, k, x)), Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), 0n), cell.is.w(n, k, x)) :
        {Nat.is_le(Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), _), Nat.add(12n, Nat.add(wx, wx))) == True{} : Bool}
      step.w.xc2(x, wx, hx)
    case Nt.Special.succ{} False{}:
      %Equal.sym(Nat, Steps.w(Cd.Cell.is(n, k, x)), Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), 0n), cell.is.w(n, k, x)) :
        {Nat.is_le(_, Nat.add(12n, Nat.add(wx, wx))) == True{} : Bool}
      step.w.xc.le2(x, wx, hx)
    case Nt.Special.wnil{} True{}:
      %Equal.sym(Nat, Steps.w(Cd.Cell.is(n, k, x)), Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), 0n), cell.is.w(n, k, x)) :
        {Nat.is_le(Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), _), Nat.add(12n, Nat.add(wx, wx))) == True{} : Bool}
      step.w.xc2(x, wx, hx)
    case Nt.Special.wnil{} False{}:
      %Equal.sym(Nat, Steps.w(Cd.Cell.is(n, k, x)), Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), 0n), cell.is.w(n, k, x)) :
        {Nat.is_le(_, Nat.add(12n, Nat.add(wx, wx))) == True{} : Bool}
      step.w.xc.le2(x, wx, hx)
    case Nt.Special.wcon{} True{}:
      %Equal.sym(Nat, Steps.w(Cd.Cell.is(n, k, x)), Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), 0n), cell.is.w(n, k, x)) :
        {Nat.is_le(Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), _), Nat.add(12n, Nat.add(wx, wx))) == True{} : Bool}
      step.w.xc2(x, wx, hx)
    case Nt.Special.wcon{} False{}:
      %Equal.sym(Nat, Steps.w(Cd.Cell.is(n, k, x)), Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), 0n), cell.is.w(n, k, x)) :
        {Nat.is_le(_, Nat.add(12n, Nat.add(wx, wx))) == True{} : Bool}
      step.w.xc.le2(x, wx, hx)
    case Nt.Special.u32{} True{}:
      %Equal.sym(Nat, Steps.w(Cd.Cell.is(n, k, x)), Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), 0n), cell.is.w(n, k, x)) :
        {Nat.is_le(Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), _), Nat.add(12n, Nat.add(wx, wx))) == True{} : Bool}
      step.w.xc2(x, wx, hx)
    case Nt.Special.u32{} False{}:
      %Equal.sym(Nat, Steps.w(Cd.Cell.is(n, k, x)), Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), 0n), cell.is.w(n, k, x)) :
        {Nat.is_le(_, Nat.add(12n, Nat.add(wx, wx))) == True{} : Bool}
      step.w.xc.le2(x, wx, hx)

def test.steps.w(o: Nt.Test, +x: Cd.Ref, +y: Cd.Ref, +wx: Nat, +wy: Nat,
  +hx: {Nat.is_le(Ref.w(x), wx) == True{} : Bool}, +hy: {Nat.is_le(Ref.w(y), wy) == True{} : Bool}) ->
  {Nat.is_le(Steps.w(Cd.Test.steps(o, x, y)), Test.w(o, wx, wy)) == True{} : Bool}:
  match o:
    case Nt.Test.eq{}:
      step.w.xy(x, y, wx, wy, hx, hy)
    case Nt.Test.lt{}:
      step.w.xy(x, y, wx, wy, hx, hy)
    case Nt.Test.is_ctor{}:
      step.w.xc(x, wx, hx)
    case Nt.Test.ctor{+k}:
      special.ctor.w(Nt.Special.of(k), k, x, wx, hx)
    case Nt.Test.count{k, n}:
      fields.is.w(Nt.Special.of(k), n, x, wx, hx)
    case Nt.Test.exact{+k, +n}:
      exact.is.w.go(Nt.Special.of(k), Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), n), n, k, x, wx, hx)
    case Nt.Test.is_pair{}:
      step.w.xc(x, wx, hx)
    case Nt.Test.pair{_}:
      step.w.xc(x, wx, hx)
    case Nt.Test.live{}:
      step.w.xc(x, wx, hx)
    case Nt.Test.fun{}:
      step.w.xc(x, wx, hx)
    case Nt.Test.exp{}:
      step.w.xc(x, wx, hx)
    case Nt.Test.is_lab{}:
      step.w.xc(x, wx, hx)
    case Nt.Test.lab{_}:
      step.w.xc(x, wx, hx)
    case Nt.Test.same{}:
      step.w.xy(x, y, wx, wy, hx, hy)
    case Nt.Test.rfl{}:
      step.w.xc(x, wx, hx)
    case Nt.Test.nil{}:
      step.w.xc(x, wx, hx)
    case Nt.Test.con{}:
      step.w.xc(x, wx, hx)
    case Nt.Test.none{}:
      step.w.xc(x, wx, hx)
    case Nt.Test.small{}:
      step.w.xc(x, wx, hx)
    case Nt.Test.bits{}:
      +sx = Nat.add(4n, Nat.add(Ref.w(x), 2n))
      +sy = Nat.add(Nat.add(4n, Nat.add(Ref.w(y), 2n)), 0n)
      +h1 : {Nat.is_le(sx, Nat.add(6n, wx)) == True{} : Bool} =
        (%K.add.comm(wx, 2n) : {Nat.is_le(sx, Nat.add(4n, _)) == True{} : Bool};
          K.le.mono(4n, Nat.add(Ref.w(x), 2n), Nat.add(wx, 2n), le.add.l(Ref.w(x), wx, 2n, hx)))
      le.add.pair(sx, Nat.add(6n, wx), sy, Nat.add(6n, wy), h1, step.w.xc(y, wy, hy))
    case Nt.Test.num{_}:
      step.w.xc(x, wx, hx)
    case Nt.Test.rel{Nt.Rel.eq{}}:
      step.w.xy(x, y, wx, wy, hx, hy)
    case Nt.Test.rel{Nt.Rel.lt{}}:
      step.w.xy(x, y, wx, wy, hx, hy)
    case Nt.Test.rel{Nt.Rel.bit{}}:
      step.w.xc(x, wx, hx)
    case Nt.Test.ptr{}:
      step.w.xc(x, wx, hx)
    case Nt.Test.data{}:
      step.w.xc(x, wx, hx)
    case Nt.Test.fwd{}:
      step.w.xc(x, wx, hx)
    case Nt.Test.arr{}:
      step.w.xc(x, wx, hx)
    case Nt.Test.unique{}:
      step.w.xc(x, wx, hx)

def test.put.le(+o: Nt.Test, +x: Cd.Ref, +y: Cd.Ref, +wx: Nat, +wy: Nat, +h: U32, +k: U32, +r: Cd.Out,
  hx: {Nat.is_le(Ref.w(x), wx) == True{} : Bool}, hy: {Nat.is_le(Ref.w(y), wy) == True{} : Bool}) ->
  {Nat.is_le(Out.w(Cd.Steps.put(Cd.Test.steps(o, x, y), h, k, r)), Nat.add(Test.w(o, wx, wy), Out.w(r))) == True{} : Bool}:
  +ss = Cd.Test.steps(o, x, y)
  %Equal.sym(Nat, Out.w(Cd.Steps.put(ss, h, k, r)), Nat.add(Steps.w(ss), Out.w(r)), steps.put.w(ss, h, k, r)) :
    {Nat.is_le(_, Nat.add(Test.w(o, wx, wy), Out.w(r))) == True{} : Bool}
  le.add.l(Steps.w(ss), Test.w(o, wx, wy), Out.w(r), test.steps.w(o, x, y, wx, wy, hx, hy))

def Calc.w(c: Cd.Calc) -> Nat:
  match c:
    case Cd.Calc{_, x, y}:
      Nat.add(4n, Nat.add(Ref.w(x), Ref.w(y)))
    case Cd.Calc.two{_, x, y, _, z}:
      Nat.add(Nat.add(4n, Nat.add(Ref.w(x), Ref.w(y))), Nat.add(4n, Ref.w(z)))

def calc.put.w(c: Cd.Calc, +d: Nat, +r: Cd.Out) ->
  {Out.w(Cd.Calc.put(c, d, r)) == Nat.add(Calc.w(c), Out.w(r)) : Nat}:
  match c:
    case Cd.Calc{+o, +x, +y}:
      +p = Cd.Put(o, x, y, d, r)
      Equal.trans(Nat, Out.w(Cd.Out.uses(p, d)), Out.w(p), Nat.add(Nat.add(4n, Nat.add(Ref.w(x), Ref.w(y))), Out.w(r)),
        out.uses.w(p, d), out.ins.w(r, Cd.Instr{o, x, y, 0, Cd.Word32.k{U32.from_nat(d)}}))
    case Cd.Calc.two{+o, +x, +y, +p, +z}:
      +g2 = Cd.Give(p, Cd.Ref.local{d}, z, d, r)
      +p2 = Cd.Put(p, Cd.Ref.local{d}, z, d, r)
      +eg2 : {Out.w(g2) == Nat.add(Nat.add(4n, Ref.w(z)), Out.w(r)) : Nat} =
        Equal.trans(Nat, Out.w(Cd.Out.uses(p2, d)), Out.w(p2), Nat.add(Nat.add(4n, Ref.w(z)), Out.w(r)),
          out.uses.w(p2, d), out.ins.w(r, Cd.Instr{p, Cd.Ref.local{d}, z, 0, Cd.Word32.k{U32.from_nat(d)}}))
      +p1 = Cd.Put(o, x, y, d, g2)
      +w1 = Nat.add(4n, Nat.add(Ref.w(x), Ref.w(y)))
      +w2 = Nat.add(4n, Ref.w(z))
      Equal.trans(Nat, Out.w(Cd.Out.uses(p1, d)), Out.w(p1), Nat.add(Nat.add(w1, w2), Out.w(r)),
        out.uses.w(p1, d),
        Equal.trans(Nat, Out.w(p1), Nat.add(w1, Out.w(g2)), Nat.add(Nat.add(w1, w2), Out.w(r)),
          out.ins.w(g2, Cd.Instr{o, x, y, 0, Cd.Word32.k{U32.from_nat(d)}}),
          Equal.trans(Nat, Nat.add(w1, Out.w(g2)), Nat.add(w1, Nat.add(w2, Out.w(r))), Nat.add(Nat.add(w1, w2), Out.w(r)),
            Equal.cong(Nat, Nat, n => Nat.add(w1, n), Out.w(g2), Nat.add(w2, Out.w(r)), eg2),
            Equal.sym(Nat, Nat.add(Nat.add(w1, w2), Out.w(r)), Nat.add(w1, Nat.add(w2, Out.w(r))), K.add.assoc(w1, w2, Out.w(r))))))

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
  hx: {Nat.is_le(Ref.w(x), wx) == True{} : Bool}, hy: {Nat.is_le(Ref.w(y), wy) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(4n, Nat.add(Ref.w(x), Ref.w(y))), Nat.add(4n, Nat.add(wx, wy))) == True{} : Bool}:
  K.le.mono(4n, Nat.add(Ref.w(x), Ref.w(y)), Nat.add(wx, wy), le.add.pair(Ref.w(x), wx, Ref.w(y), wy, hx, hy))

def cw.xc(+x: Cd.Ref, +wx: Nat, hx: {Nat.is_le(Ref.w(x), wx) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(4n, Nat.add(Ref.w(x), 2n)), Nat.add(6n, wx)) == True{} : Bool}:
  %K.add.comm(wx, 2n) : {Nat.is_le(Nat.add(4n, Nat.add(Ref.w(x), 2n)), Nat.add(4n, _)) == True{} : Bool}
  K.le.mono(4n, Nat.add(Ref.w(x), 2n), Nat.add(wx, 2n), le.add.l(Ref.w(x), wx, 2n, hx))

def cw.xa(+x: Cd.Ref, +wx: Nat, hx: {Nat.is_le(Ref.w(x), wx) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(4n, Nat.add(Ref.w(x), 0n)), Nat.add(4n, wx)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(Ref.w(x), 0n), Ref.w(x), K.add.zero(Ref.w(x))) : {Nat.is_le(Nat.add(4n, _), Nat.add(4n, wx)) == True{} : Bool}
  K.le.mono(4n, Ref.w(x), wx, hx)

def cw.fit(+x: Cd.Ref, +wx: Nat, hx: {Nat.is_le(Ref.w(x), wx) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), 6n), Nat.add(12n, wx)) == True{} : Bool}:
  %K.add.comm(Nat.add(6n, wx), 6n) : {Nat.is_le(Nat.add(Nat.add(4n, Nat.add(Ref.w(x), 2n)), 6n), _) == True{} : Bool}
  le.add.l(Nat.add(4n, Nat.add(Ref.w(x), 2n)), Nat.add(6n, wx), 6n, cw.xc(x, wx, hx))

def prim.calc.w(p: Nt.Prim, +x: Cd.Ref, +y: Cd.Ref, +wx: Nat, +wy: Nat,
  +hx: {Nat.is_le(Ref.w(x), wx) == True{} : Bool}, +hy: {Nat.is_le(Ref.w(y), wy) == True{} : Bool}) ->
  {Nat.is_le(Calc.w(Cd.Prim.calc(p, x, y)), Prim.w(p, wx, wy)) == True{} : Bool}:
  match p:
    case Nt.Prim.nat_add{}: cw.xy(x, y, wx, wy, hx, hy)
    case Nt.Prim.nat_sub{}: cw.xy(x, y, wx, wy, hx, hy)
    case Nt.Prim.nat_mul{}: cw.xy(x, y, wx, wy, hx, hy)
    case Nt.Prim.nat_double{}: cw.xy(x, x, wx, wx, hx, hx)
    case Nt.Prim.nat_pred{}: cw.xc(x, wx, hx)
    case Nt.Prim.nat_div{}: cw.xy(x, y, wx, wy, hx, hy)
    case Nt.Prim.nat_mod{}: cw.xy(x, y, wx, wy, hx, hy)
    case Nt.Prim.u32_add{}: cw.xy(x, y, wx, wy, hx, hy)
    case Nt.Prim.u32_sub{}: cw.xy(x, y, wx, wy, hx, hy)
    case Nt.Prim.u32_mul{}: cw.xy(x, y, wx, wy, hx, hy)
    case Nt.Prim.u32_div{}: cw.xy(x, y, wx, wy, hx, hy)
    case Nt.Prim.u32_mod{}: cw.xy(x, y, wx, wy, hx, hy)
    case Nt.Prim.u32_and{}: cw.xy(x, y, wx, wy, hx, hy)
    case Nt.Prim.u32_or{}: cw.xy(x, y, wx, wy, hx, hy)
    case Nt.Prim.u32_xor{}: cw.xy(x, y, wx, wy, hx, hy)
    case Nt.Prim.u32_not{}: cw.xc(x, wx, hx)
    case Nt.Prim.u32_inc{}: cw.xc(x, wx, hx)
    case Nt.Prim.u32_shl{}: cw.xc(x, wx, hx)
    case Nt.Prim.u32_shr{}: cw.xc(x, wx, hx)
    case Nt.Prim.u32_shln{}: cw.xy(x, y, wx, wy, hx, hy)
    case Nt.Prim.u32_shrn{}: cw.xy(x, y, wx, wy, hx, hy)
    case Nt.Prim.u32_to_nat{}: cw.xc(x, wx, hx)
    case Nt.Prim.u32_count{_}: cw.xc(x, wx, hx)
    case Nt.Prim.u32_from_nat{}: cw.xc(x, wx, hx)
    case Nt.Prim.u32_fit{_}: cw.fit(x, wx, hx)
    case Nt.Prim.word_u32{_}: cw.xc(x, wx, hx)
    case Nt.Prim.word_nat{_}: cw.xc(x, wx, hx)
    case Nt.Prim.u32_word{}: cw.xc(x, wx, hx)
    case Nt.Prim.word_tail{_}: cw.xc(x, wx, hx)
    case Nt.Prim.f32{_}: cw.xy(x, y, wx, wy, hx, hy)

def op.calc.w(o: Nt.Op, +x: Cd.Ref, +y: Cd.Ref, +wx: Nat, +wy: Nat,
  +hx: {Nat.is_le(Ref.w(x), wx) == True{} : Bool}, +hy: {Nat.is_le(Ref.w(y), wy) == True{} : Bool}) ->
  {Nat.is_le(Calc.w(Cd.Op.calc(o, x, y)), Op.w(o, wx, wy)) == True{} : Bool}:
  match o:
    case Nt.Op.q1{}: cw.xc(x, wx, hx)
    case Nt.Op.succ{}: cw.xc(x, wx, hx)
    case Nt.Op.cons{}: cw.xy(x, y, wx, wy, hx, hy)
    case Nt.Op.snoc{}: cw.xy(x, y, wx, wy, hx, hy)
    case Nt.Op.to_u32{}: cw.xc(x, wx, hx)
    case Nt.Op.label{}: cw.xa(x, wx, hx)
    case Nt.Op.build{}: cw.xy(x, y, wx, wy, hx, hy)
    case Nt.Op.odd{}: cw.xa(x, wx, hx)
    case Nt.Op.data{}: cw.xc(x, wx, hx)
    case Nt.Op.prim{p}: prim.calc.w(p, x, y, wx, wy, hx, hy)
    case Nt.Op.move{}: cw.xy(x, y, wx, wy, hx, hy)
    case Nt.Op.adr{}: cw.xc(x, wx, hx)
    case Nt.Op.fwd{}: cw.xc(x, wx, hx)
    case Nt.Op.size{}: cw.xy(x, y, wx, wy, hx, hy)
    case Nt.Op.plus{}: cw.xy(x, y, wx, wy, hx, hy)
    case Nt.Op.minus{}: cw.xy(x, y, wx, wy, hx, hy)
    case Nt.Op.at{}: cw.xy(x, y, wx, wy, hx, hy)
    case Nt.Op.span{}: cw.xy(x, y, wx, wy, hx, hy)
    case Nt.Op.add{}: cw.xy(x, y, wx, wy, hx, hy)
    case Nt.Op.sub{}: cw.xy(x, y, wx, wy, hx, hy)
    case Nt.Op.half{}: cw.xc(x, wx, hx)
    case Nt.Op.words{}: cw.xa(x, wx, hx)
    case Nt.Op.slot{}: cw.xy(x, y, wx, wy, hx, hy)
    case Nt.Op.left{}: cw.xa(x, wx, hx)
    case Nt.Op.right{}: cw.xa(x, wx, hx)
    case Nt.Op.from{}: cw.xa(x, wx, hx)
    case Nt.Op.count{}: cw.xa(x, wx, hx)
    case Nt.Op.arr{}: cw.xy(x, y, wx, wy, hx, hy)
    case Nt.Op.num{}: cw.xc(x, wx, hx)
    case Nt.Op.mul{}: cw.xy(x, y, wx, wy, hx, hy)
    case Nt.Op.u32_of_num{}: cw.xc(x, wx, hx)
    case Nt.Op.share{}: cw.xc(x, wx, hx)
    case Nt.Op.keep{}: cw.xy(x, y, wx, wy, hx, hy)
    case Nt.Op.own{}: cw.xy(x, y, wx, wy, hx, hy)
    case Nt.Op.fresh{}: cw.xc(x, wx, hx)

def op.calc.le(+o: Nt.Op, +x: Cd.Ref, +y: Cd.Ref, +wx: Nat, +wy: Nat, +d: Nat, +r: Cd.Out,
  hx: {Nat.is_le(Ref.w(x), wx) == True{} : Bool}, hy: {Nat.is_le(Ref.w(y), wy) == True{} : Bool}) ->
  {Nat.is_le(Out.w(Cd.Calc.put(Cd.Op.calc(o, x, y), d, r)), Nat.add(Op.w(o, wx, wy), Out.w(r))) == True{} : Bool}:
  +c = Cd.Op.calc(o, x, y)
  %Equal.sym(Nat, Out.w(Cd.Calc.put(c, d, r)), Nat.add(Calc.w(c), Out.w(r)), calc.put.w(c, d, r)) :
    {Nat.is_le(_, Nat.add(Op.w(o, wx, wy), Out.w(r))) == True{} : Bool}
  le.add.l(Calc.w(c), Op.w(o, wx, wy), Out.w(r), op.calc.w(o, x, y, wx, wy, hx, hy))

def Field.w(s: Nt.Special, +wx: Nat) -> Nat:
  match s:
    case Nt.Special.none{}:
      Nat.add(6n, wx)
    case _:
      Nat.add(Nat.add(6n, wx), Nat.add(Nat.add(6n, wx), Nat.add(4n, Nat.add(6n, wx))))

def special.field.w(s: Nt.Special, i: Nat, +x: Cd.Ref, +wx: Nat,
  hx: {Nat.is_le(Ref.w(x), wx) == True{} : Bool}) ->
  {Nat.is_le(Calc.w(Cd.Special.field(s, i, x)), Nat.add(6n, wx)) == True{} : Bool}:
  match s i:
    case Nt.Special.succ{} _:
      cw.xc(x, wx, hx)
    case Nt.Special.wcon{} 0n:
      K.le.trans(Nat.add(4n, Nat.add(Ref.w(x), 0n)), Nat.add(4n, wx), Nat.add(6n, wx),
        cw.xa(x, wx, hx), le.add.l(4n, 6n, wx, {==}))
    case Nt.Special.wcon{} 1n+_:
      cw.xc(x, wx, hx)
    case Nt.Special.zero{} _:
      cw.xc(x, wx, hx)
    case Nt.Special.wnil{} _:
      cw.xc(x, wx, hx)
    case Nt.Special.u32{} _:
      cw.xc(x, wx, hx)
    case Nt.Special.none{} _:
      cw.xc(x, wx, hx)

def field.put.special(+s0: Nt.Special, +i: Nat, +x: Cd.Ref, +wx: Nat, +d: Nat, +r: Cd.Out,
  +hx: {Nat.is_le(Ref.w(x), wx) == True{} : Bool}) ->
  {Nat.is_le(Out.w(Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(Cd.Load.put(x, i, d, r)),
    Cd.Calc.put(Cd.Special.field(s0, i, x), d, Cd.Go(Cd.Out.count(r), Cd.Load.put(x, i, d, r))))),
    Nat.add(Nat.add(Nat.add(6n, wx), Nat.add(Nat.add(6n, wx), Nat.add(4n, Nat.add(6n, wx)))), Out.w(r))) == True{} : Bool}:
  +cell = Cd.Load.put(x, i, d, r)
  +go = Cd.Go(Cd.Out.count(r), cell)
  +sf = Cd.Special.field(s0, i, x)
  +calc = Cd.Calc.put(sf, d, go)
  +hcell : {Nat.is_le(Out.w(cell), Nat.add(Nat.add(6n, wx), Out.w(r))) == True{} : Bool} =
    give.le.xc(Ma.Op.load{}, x, wx, Cd.Word32.k{U32.from_nat(i)}, Cd.Word32.k{0}, d, r, hx)
  +hgo = step.le(Out.w(go), 4n, Out.w(cell), Nat.add(6n, wx), Out.w(r), go.le4(Cd.Out.count(r), cell), hcell)
  +hcalc1 : {Nat.is_le(Out.w(calc), Nat.add(Nat.add(6n, wx), Out.w(go))) == True{} : Bool} =
    (%Equal.sym(Nat, Out.w(calc), Nat.add(Calc.w(sf), Out.w(go)), calc.put.w(sf, d, go)) :
      {Nat.is_le(_, Nat.add(Nat.add(6n, wx), Out.w(go))) == True{} : Bool};
      le.add.l(Calc.w(sf), Nat.add(6n, wx), Out.w(go), special.field.w(s0, i, x, wx, hx)))
  +hcalc = step.le(Out.w(calc), Nat.add(6n, wx), Out.w(go), Nat.add(4n, Nat.add(6n, wx)), Out.w(r), hcalc1, hgo)
  step.le(
    Out.w(Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(cell), calc)),
    Nat.add(6n, wx), Out.w(calc), Nat.add(Nat.add(6n, wx), Nat.add(4n, Nat.add(6n, wx))), Out.w(r),
    ins.le.xc(Ma.Op.kind{}, x, wx, Cd.Word32.k{0}, Cd.Word32.k{64}, 0, Cd.Far(Cd.Out.count(cell), calc), calc, hx), hcalc)

def field.put.le(s: Nt.Special, +i: Nat, +x: Cd.Ref, +wx: Nat, +d: Nat, +r: Cd.Out,
  +hx: {Nat.is_le(Ref.w(x), wx) == True{} : Bool}) ->
  {Nat.is_le(Out.w(Cd.Field.put(s, i, x, d, r)), Nat.add(Field.w(s, wx), Out.w(r))) == True{} : Bool}:
  match s:
    case Nt.Special.none{}:
      give.le.xc(Ma.Op.load{}, x, wx, Cd.Word32.k{U32.from_nat(i)}, Cd.Word32.k{0}, d, r, hx)
    case Nt.Special.zero{}:
      field.put.special(Nt.Special.zero{}, i, x, wx, d, r, hx)
    case Nt.Special.succ{}:
      field.put.special(Nt.Special.succ{}, i, x, wx, d, r, hx)
    case Nt.Special.wnil{}:
      field.put.special(Nt.Special.wnil{}, i, x, wx, d, r, hx)
    case Nt.Special.wcon{}:
      field.put.special(Nt.Special.wcon{}, i, x, wx, d, r, hx)
    case Nt.Special.u32{}:
      field.put.special(Nt.Special.u32{}, i, x, wx, d, r, hx)

def grow.put.le(+b: U32, x: Cd.Ref, +d: Nat, +t: Nat, r: Cd.Out) ->
  {Nat.is_le(Out.w(Cd.Grow.put(b, x, d, t, r)), Nat.add(60n, Out.w(r))) == True{} : Bool}:
  match x r:
    case Cd.Ref.local{_} Cd.Out{_, _, +xs}:
      le.add.l(56n, 60n, Instrs.w(xs), {==})
    case Cd.Ref.const{_, _} Cd.Out{_, _, +xs}:
      K.le.refl(Nat.add(60n, Instrs.w(xs)))
    case Cd.Ref.cell{_, _} Cd.Out{_, _, +xs}:
      le.add.l(56n, 60n, Instrs.w(xs), {==})
    case Cd.Ref.reg{_} Cd.Out{_, _, +xs}:
      le.add.l(56n, 60n, Instrs.w(xs), {==})
    case Cd.Ref.any{} Cd.Out{_, _, +xs}:
      le.add.l(56n, 60n, Instrs.w(xs), {==})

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
      Nat.add(Exp.w.go(x, True{}), Nat.add(Exp.w.go(y, True{}), Nat.add(4n, Nat.add(Exp.rw(x), Exp.rw(y)))))
    case Nt.Exp.op{o, +x, +y}:
      Nat.add(Exp.w.go(x, True{}), Nat.add(Exp.w.go(y, True{}), Op.w(o, Exp.rw(x), Exp.rw(y))))
    case Nt.Exp.if{o, +x, +y, a, b}:
      Nat.add(Exp.w.go(x, True{}), Nat.add(Exp.w.go(y, True{}), Nat.add(Test.w(o, Exp.rw(x), Exp.rw(y)), Nat.add(Exp.w.go(a, False{}), Nat.add(4n, Exp.w.go(b, False{}))))))

def Exp.w(e: Nt.Exp) -> Nat:
  Exp.w.go(e, False{})

def Exp.nw(e: Nt.Exp) -> Nat:
  Exp.w.go(e, True{})

def exp.nw.none(e: Nt.Exp, ok: Bool, h: {Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, ok)) == False{} : Bool}) ->
  {Exp.w(e) == Exp.nw(e) : Nat}:
  match e:
    case Nt.Exp.loc{i}:
      K.ft({Exp.w(Nt.Exp.loc{i}) == Exp.nw(Nt.Exp.loc{i}) : Nat}, h)
    case Nt.Exp.imm{+w}:
      K.ft({Exp.w(Nt.Exp.imm{w}) == Exp.nw(Nt.Exp.imm{w}) : Nat}, h)
    case Nt.Exp.reg{i}:
      K.ft({Exp.w(Nt.Exp.reg{i}) == Exp.nw(Nt.Exp.reg{i}) : Nat}, h)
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

def pick.le(b: Bool, +o1: Cd.Out, +o2: Cd.Out, +w: Nat,
  h1: {Nat.is_le(Out.w(o1), w) == True{} : Bool},
  h2: {Nat.is_le(Out.w(o2), w) == True{} : Bool}) ->
  {Nat.is_le(Out.w(Bool.pick(Cd.Out, b, o1, o2)), w) == True{} : Bool}:
  match b:
    case True{}:
      h1
    case False{}:
      h2

def need.of.go(+x: Nt.Exp, +ok: Bool, b: Bool, +t: Nat, +r: Cd.Out,
  eb: {Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, ok)) == b : Bool},
  hp: {Nat.is_le(Out.w(Cd.Exp.put(x, t, t, r)), Nat.add(Exp.w(x), Out.w(r))) == True{} : Bool}) ->
  {Nat.is_le(Out.w(Bool.pick(Cd.Out, b, r, Cd.Exp.put(x, t, t, r))), Nat.add(Exp.nw(x), Out.w(r))) == True{} : Bool}:
  match b eb:
    case True{} _:
      le.add.r(Exp.nw(x), Out.w(r))
    case False{} ef:
      %exp.nw.none(x, ok, ef) : {Nat.is_le(Out.w(Cd.Exp.put(x, t, t, r)), Nat.add(_, Out.w(r))) == True{} : Bool}
      hp

def need.of(+x: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out,
  hp: {Nat.is_le(Out.w(Cd.Exp.put(x, t, t, r)), Nat.add(Exp.w(x), Out.w(r))) == True{} : Bool}) ->
  {Nat.is_le(Out.w(Cd.Exp.need(x, ok, t, r)), Nat.add(Exp.nw(x), Out.w(r))) == True{} : Bool}:
  need.of.go(x, ok, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, ok)), t, r, {==}, hp)

def pick.need.le(+x: Nt.Exp, +ok: Bool, b: Bool, +o1: Cd.Out, +t: Nat, +r2: Cd.Out, +w: Nat, +r: Cd.Out,
  eb: {Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, ok)) == b : Bool},
  h1: {Nat.is_le(Out.w(o1), Nat.add(w, Out.w(r))) == True{} : Bool},
  hp: {Nat.is_le(Out.w(Cd.Exp.put(x, t, t, r2)), Nat.add(Exp.w(x), Out.w(r2))) == True{} : Bool},
  h2: {Nat.is_le(Out.w(r2), Nat.add(w, Out.w(r))) == True{} : Bool}) ->
  {Nat.is_le(Out.w(Bool.pick(Cd.Out, b, o1, Cd.Exp.put(x, t, t, r2))), Nat.add(Nat.add(Exp.nw(x), w), Out.w(r))) == True{} : Bool}:
  match b eb:
    case True{} _:
      K.le.trans(Out.w(o1), Nat.add(w, Out.w(r)), Nat.add(Nat.add(Exp.nw(x), w), Out.w(r)),
        h1, le.add.l(w, Nat.add(Exp.nw(x), w), Out.w(r), le.add.r(Exp.nw(x), w)))
    case False{} ef:
      %exp.nw.none(x, ok, ef) : {Nat.is_le(Out.w(Cd.Exp.put(x, t, t, r2)), Nat.add(Nat.add(_, w), Out.w(r))) == True{} : Bool}
      step.le(Out.w(Cd.Exp.put(x, t, t, r2)), Exp.w(x), Out.w(r2), w, Out.w(r), hp, h2)

def exp.put.le(e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out) ->
  {Nat.is_le(Out.w(Cd.Exp.put(e, d, t, r)), Nat.add(Exp.w(e), Out.w(r))) == True{} : Bool}:
  match e:
    case Nt.Exp.loc{i}:
      give.loc.le4(Ma.Op.move{}, i, d, r)
    case Nt.Exp.imm{+w}:
      give.le.x(Ma.Op.move{}, Cd.Wd.ref(w), 2n, d, r, ref.w.le(Cd.Wd.ref(w)))
    case Nt.Exp.reg{i}:
      give.reg.le4(Ma.Op.move{}, U32.add(8, U32.from_nat(i)), d, r)
    case Nt.Exp.load{+x, +i}:
      +rx = Cd.Exp.ref(x, False{}, t)
      +o1 = Cd.Give(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r)
      +o2 = Cd.Load.put(rx, i, d, r)
      +r2 = Cd.Load.put(Cd.Ref.local{t}, i, d, r)
      +w = Nat.add(6n, Exp.rw(x))
      +h1 : {Nat.is_le(Out.w(o1), Nat.add(Nat.add(Exp.nw(x), w), Out.w(r))) == True{} : Bool} =
        K.le.trans(Out.w(o1), Nat.add(4n, Out.w(r)), Nat.add(Nat.add(Exp.nw(x), w), Out.w(r)),
          give.le.x(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), 0n, d, r, exp.ref.w(Nt.Exp.load{x, i}, True{}, t)),
          le.add.l(4n, Nat.add(Exp.nw(x), w), Out.w(r),
            K.le.trans(4n, w, Nat.add(Exp.nw(x), w),
              K.le.trans(4n, 6n, w, {==}, K.le.add(6n, Exp.rw(x))),
              le.add.r(Exp.nw(x), w))))
      +hr2 : {Nat.is_le(Out.w(r2), Nat.add(w, Out.w(r))) == True{} : Bool} =
        K.le.trans(Out.w(r2), Nat.add(6n, Out.w(r)), Nat.add(w, Out.w(r)),
          give.le.xc(Ma.Op.load{}, Cd.Ref.local{t}, 0n, Cd.Word32.k{U32.from_nat(i)}, Cd.Word32.k{0}, d, r, {==}),
          le.add.l(6n, w, Out.w(r), K.le.add(6n, Exp.rw(x))))
      +h2 = pick.need.le(x, False{}, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})),
        o2, t, r2, w, r, {==},
        give.le.xc(Ma.Op.load{}, rx, Exp.rw(x), Cd.Word32.k{U32.from_nat(i)}, Cd.Word32.k{0}, d, r, exp.ref.w(x, False{}, t)),
        exp.put.le(x, t, t, r2), hr2)
      pick.le(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.load{x, i}, True{})),
        o1, Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), o2, Cd.Exp.put(x, t, t, r2)),
        Nat.add(Nat.add(Exp.nw(x), w), Out.w(r)), h1, h2)
    case Nt.Exp.field{+k, +x, +i}:
      +o = Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r)
      step.le(
        Out.w(Cd.Exp.need(x, False{}, t, o)),
        Exp.nw(x), Out.w(o), Field.w(Nt.Special.of(k), Exp.rw(x)), Out.w(r),
        need.of(x, False{}, t, o, exp.put.le(x, t, t, o)),
        field.put.le(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), Exp.rw(x), d, r, exp.ref.w(x, False{}, t)))
    case Nt.Exp.byte{+x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +o = Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r)
      +p = Cd.Exp.need(y, ok, u, o)
      +w = Nat.add(4n, Nat.add(Exp.rw(x), Exp.rw(y)))
      +hp = step.le(Out.w(p), Exp.nw(y), Out.w(o), w, Out.w(r),
        need.of(y, ok, u, o, exp.put.le(y, u, u, o)),
        give.le.xy(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), Exp.rw(x), Exp.rw(y), d, r,
          exp.ref.w(x, True{}, t), exp.ref.w(y, ok, u)))
      step.le(Out.w(Cd.Exp.need(x, True{}, t, p)), Exp.nw(x), Out.w(p), Nat.add(Exp.nw(y), w), Out.w(r),
        need.of(x, True{}, t, p, exp.put.le(x, t, t, p)), hp)
    case Nt.Exp.op{+o, +x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +q = Cd.Calc.put(Cd.Op.calc(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), d, r)
      +p = Cd.Exp.need(y, ok, u, q)
      +hp = step.le(Out.w(p), Exp.nw(y), Out.w(q), Op.w(o, Exp.rw(x), Exp.rw(y)), Out.w(r),
        need.of(y, ok, u, q, exp.put.le(y, u, u, q)),
        op.calc.le(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), Exp.rw(x), Exp.rw(y), d, r,
          exp.ref.w(x, True{}, t), exp.ref.w(y, ok, u)))
      step.le(Out.w(Cd.Exp.need(x, True{}, t, p)), Exp.nw(x), Out.w(p), Nat.add(Exp.nw(y), Op.w(o, Exp.rw(x), Exp.rw(y))), Out.w(r),
        need.of(x, True{}, t, p, exp.put.le(x, t, t, p)), hp)
    case Nt.Exp.if{+o, +x, +y, +a, +b}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +m = Cd.Exp.put(b, d, t, r)
      +go = Cd.Go(Cd.Out.count(r), m)
      +h = Cd.Exp.put(a, d, t, go)
      +q = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
      +p = Cd.Exp.need(y, ok, u, q)
      +tw = Test.w(o, Exp.rw(x), Exp.rw(y))
      +hgo = step.le(Out.w(go), 4n, Out.w(m), Exp.w(b), Out.w(r), go.le4(Cd.Out.count(r), m), exp.put.le(b, d, t, r))
      +hh = step.le(Out.w(h), Exp.w(a), Out.w(go), Nat.add(4n, Exp.w(b)), Out.w(r), exp.put.le(a, d, t, go), hgo)
      +hq = step.le(Out.w(q), tw, Out.w(h), Nat.add(Exp.w(a), Nat.add(4n, Exp.w(b))), Out.w(r),
        test.put.le(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), Exp.rw(x), Exp.rw(y), Cd.Out.count(h), Cd.Out.count(m), h,
          exp.ref.w(x, True{}, t), exp.ref.w(y, ok, u)), hh)
      +hp = step.le(Out.w(p), Exp.nw(y), Out.w(q), Nat.add(tw, Nat.add(Exp.w(a), Nat.add(4n, Exp.w(b)))), Out.w(r),
        need.of(y, ok, u, q, exp.put.le(y, u, u, q)), hq)
      step.le(Out.w(Cd.Exp.need(x, True{}, t, p)), Exp.nw(x), Out.w(p),
        Nat.add(Exp.nw(y), Nat.add(tw, Nat.add(Exp.w(a), Nat.add(4n, Exp.w(b))))), Out.w(r),
        need.of(x, True{}, t, p, exp.put.le(x, t, t, p)), hp)

def exp.need.le(+x: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out) ->
  {Nat.is_le(Out.w(Cd.Exp.need(x, ok, t, r)), Nat.add(Exp.nw(x), Out.w(r))) == True{} : Bool}:
  need.of(x, ok, t, r, exp.put.le(x, t, t, r))

# Jumps, Gotos, Calls, Cells
# --------------------------

def args.one.le(+one: Ma.Op, +x: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out) ->
  {Nat.is_le(Out.w(Cd.Args.one(one, x, i, t, r)), Nat.add(Nat.add(Exp.nw(x), Nat.add(4n, Exp.rw(x))), Out.w(r))) == True{} : Bool}:
  +p = Cd.Put(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r)
  step.le(Out.w(Cd.Exp.need(x, True{}, t, p)), Exp.nw(x), Out.w(p), Nat.add(4n, Exp.rw(x)), Out.w(r),
    exp.need.le(x, True{}, t, p),
    ins.le.x(one, Cd.Exp.ref(x, True{}, t), Exp.rw(x), 0, Cd.Word32.k{U32.from_nat(i)}, r, exp.ref.w(x, True{}, t)))

def args.two.le(+two: Ma.Op, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out) ->
  {Nat.is_le(Out.w(Cd.Args.two(two, x, y, i, t, r)), Nat.add(Nat.add(Exp.nw(x), Nat.add(Exp.nw(y), Nat.add(4n, Nat.add(Exp.rw(x), Exp.rw(y))))), Out.w(r))) == True{} : Bool}:
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  +p = Cd.Put(two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r)
  +q = Cd.Exp.need(y, ok, u, p)
  +w = Nat.add(4n, Nat.add(Exp.rw(x), Exp.rw(y)))
  +hq = step.le(Out.w(q), Exp.nw(y), Out.w(p), w, Out.w(r),
    exp.need.le(y, ok, u, p),
    ins.le.xy(two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), Exp.rw(x), Exp.rw(y), 0, Cd.Word32.k{U32.from_nat(i)}, r,
      exp.ref.w(x, True{}, t), exp.ref.w(y, ok, u)))
  step.le(Out.w(Cd.Exp.need(x, True{}, t, q)), Exp.nw(x), Out.w(q), Nat.add(Exp.nw(y), w), Out.w(r),
    exp.need.le(x, True{}, t, q), hq)

def Jump.w(es: List<&2, Nt.Exp>) -> Nat:
  match es:
    case Nil{}:
      4n
    case Con{+x, Nil{}}:
      Nat.add(Exp.nw(x), Nat.add(4n, Exp.rw(x)))
    case Con{+x, Con{+y, Nil{}}}:
      Nat.add(Exp.nw(x), Nat.add(Exp.nw(y), Nat.add(4n, Nat.add(Exp.rw(x), Exp.rw(y)))))
    case Con{+x, Con{+y, Con{z, rest}}}:
      Nat.add(Nat.add(Exp.nw(x), Nat.add(Exp.nw(y), Nat.add(4n, Nat.add(Exp.rw(x), Exp.rw(y))))), Jump.w(Con{z, rest}))

def jump.put.le(es: List<&2, Nt.Exp>, +f: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out) ->
  {Nat.is_le(Out.w(Cd.Jump.put(es, f, i, t, r)), Nat.add(Jump.w(es), Out.w(r))) == True{} : Bool}:
  match es:
    case Nil{}:
      ins.le4(Ma.Op.jump{}, 0, f, r)
    case Con{+x, Nil{}}:
      +l = Cd.Last(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r)
      step.le(Out.w(Cd.Exp.need(x, False{}, t, l)), Exp.nw(x), Out.w(l), Nat.add(4n, Exp.rw(x)), Out.w(r),
        exp.need.le(x, False{}, t, l),
        ins.le.x(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Exp.rw(x), U32.from_nat(i), f, r, exp.ref.w(x, False{}, t)))
    case Con{+x, Con{+y, Nil{}}}:
      +u = Cd.Exp.next(x, False{}, t)
      +l = Cd.Last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r)
      +q = Cd.Exp.need(y, False{}, u, l)
      +w = Nat.add(4n, Nat.add(Exp.rw(x), Exp.rw(y)))
      +hq = step.le(Out.w(q), Exp.nw(y), Out.w(l), w, Out.w(r),
        exp.need.le(y, False{}, u, l),
        ins.le.xy(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), Exp.rw(x), Exp.rw(y), U32.from_nat(i), f, r,
          exp.ref.w(x, False{}, t), exp.ref.w(y, False{}, u)))
      step.le(Out.w(Cd.Exp.need(x, False{}, t, q)), Exp.nw(x), Out.w(q), Nat.add(Exp.nw(y), w), Out.w(r),
        exp.need.le(x, False{}, t, q), hq)
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +tail = Cd.Jump.put(Con{z, rest}, f, 2n+i, t, r)
      step.le(
        Out.w(Cd.Args.two(Ma.Op.arg_two{}, x, y, i, t, tail)),
        Nat.add(Exp.nw(x), Nat.add(Exp.nw(y), Nat.add(4n, Nat.add(Exp.rw(x), Exp.rw(y))))),
        Out.w(tail), Jump.w(Con{z, rest}), Out.w(r),
        args.two.le(Ma.Op.arg_two{}, x, y, i, t, tail),
        jump.put.le(Con{z, rest}, f, 2n+i, t, r))

def Goto.w(es: List<&2, Nt.Exp>, +g: Nt.Exp) -> Nat:
  match es:
    case Nil{}:
      Nat.add(Exp.nw(g), Nat.add(4n, Exp.rw(g)))
    case Con{+y, Nil{}}:
      Nat.add(Exp.nw(g), Nat.add(Exp.nw(y), Nat.add(4n, Nat.add(Exp.rw(g), Exp.rw(y)))))
    case Con{+x, Con{y, Nil{}}}:
      Nat.add(Nat.add(Exp.nw(x), Nat.add(4n, Exp.rw(x))), Goto.w(Con{y, Nil{}}, g))
    case Con{+x, Con{+y, Con{z, rest}}}:
      Nat.add(Nat.add(Exp.nw(x), Nat.add(Exp.nw(y), Nat.add(4n, Nat.add(Exp.rw(x), Exp.rw(y))))), Goto.w(Con{z, rest}, g))

def goto.put.le(es: List<&2, Nt.Exp>, +g: Nt.Exp, +n: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out) ->
  {Nat.is_le(Out.w(Cd.Goto.put(es, g, n, i, t, r)), Nat.add(Goto.w(es, g), Out.w(r))) == True{} : Bool}:
  match es:
    case Nil{}:
      +l = Cd.Last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n, r)
      step.le(Out.w(Cd.Exp.need(g, False{}, t, l)), Exp.nw(g), Out.w(l), Nat.add(4n, Exp.rw(g)), Out.w(r),
        exp.need.le(g, False{}, t, l),
        ins.le.x(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Exp.rw(g), 0, n, r, exp.ref.w(g, False{}, t)))
    case Con{+y, Nil{}}:
      +u = Cd.Exp.next(g, False{}, t)
      +l = Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n, r)
      +q = Cd.Exp.need(y, False{}, u, l)
      +w = Nat.add(4n, Nat.add(Exp.rw(g), Exp.rw(y)))
      +hq = step.le(Out.w(q), Exp.nw(y), Out.w(l), w, Out.w(r),
        exp.need.le(y, False{}, u, l),
        ins.le.xy(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), Exp.rw(g), Exp.rw(y), U32.from_nat(i), n, r,
          exp.ref.w(g, False{}, t), exp.ref.w(y, False{}, u)))
      step.le(Out.w(Cd.Exp.need(g, False{}, t, q)), Exp.nw(g), Out.w(q), Nat.add(Exp.nw(y), w), Out.w(r),
        exp.need.le(g, False{}, t, q), hq)
    case Con{+x, Con{+y, Nil{}}}:
      +tail = Cd.Goto.put(Con{y, Nil{}}, g, n, 1n+i, t, r)
      step.le(
        Out.w(Cd.Args.one(Ma.Op.arg{}, x, i, t, tail)),
        Nat.add(Exp.nw(x), Nat.add(4n, Exp.rw(x))),
        Out.w(tail), Goto.w(Con{y, Nil{}}, g), Out.w(r),
        args.one.le(Ma.Op.arg{}, x, i, t, tail),
        goto.put.le(Con{y, Nil{}}, g, n, 1n+i, t, r))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +tail = Cd.Goto.put(Con{z, rest}, g, n, 2n+i, t, r)
      step.le(
        Out.w(Cd.Args.two(Ma.Op.arg_two{}, x, y, i, t, tail)),
        Nat.add(Exp.nw(x), Nat.add(Exp.nw(y), Nat.add(4n, Nat.add(Exp.rw(x), Exp.rw(y))))),
        Out.w(tail), Goto.w(Con{z, rest}, g), Out.w(r),
        args.two.le(Ma.Op.arg_two{}, x, y, i, t, tail),
        goto.put.le(Con{z, rest}, g, n, 2n+i, t, r))

def Call.w(es: List<&2, Nt.Exp>) -> Nat:
  match es:
    case Nil{}:
      6n
    case Con{+x, Nil{}}:
      Nat.add(Exp.nw(x), Nat.add(4n, Nat.add(Exp.rw(x), 2n)))
    case Con{+x, Con{y, Nil{}}}:
      Nat.add(Nat.add(Exp.nw(x), Nat.add(4n, Exp.rw(x))), Call.w(Con{y, Nil{}}))
    case Con{+x, Con{+y, Con{z, rest}}}:
      Nat.add(Nat.add(Exp.nw(x), Nat.add(Exp.nw(y), Nat.add(4n, Nat.add(Exp.rw(x), Exp.rw(y))))), Call.w(Con{z, rest}))

def call.put.le(es: List<&2, Nt.Exp>, +f: Cd.Ref, +d: Nat, +i: Nat, +t: Nat, +r: Cd.Out) ->
  {Nat.is_le(Out.w(Cd.Call.put(es, f, d, i, t, r)), Nat.add(Call.w(es), Out.w(r))) == True{} : Bool}:
  match es:
    case Nil{}:
      +l = Cd.Last(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r)
      %Equal.sym(Nat, Out.w(Cd.Out.uses(l, d)), Out.w(l), out.uses.w(l, d)) :
        {Nat.is_le(_, Nat.add(6n, Out.w(r))) == True{} : Bool}
      ins.le.y(Ma.Op.call{}, f, 2n, 0, Cd.Word32.k{U32.from_nat(d)}, r, ref.w.le(f))
    case Con{+x, Nil{}}:
      +l = Cd.Last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r)
      +lu = Cd.Out.uses(l, d)
      +w = Nat.add(4n, Nat.add(Exp.rw(x), 2n))
      +hlu : {Nat.is_le(Out.w(lu), Nat.add(w, Out.w(r))) == True{} : Bool} =
        (%Equal.sym(Nat, Out.w(lu), Out.w(l), out.uses.w(l, d)) : {Nat.is_le(_, Nat.add(w, Out.w(r))) == True{} : Bool};
          ins.le.xy(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, Exp.rw(x), 2n, U32.from_nat(i), Cd.Word32.k{U32.from_nat(d)}, r,
            exp.ref.w(x, False{}, t), ref.w.le(f)))
      step.le(Out.w(Cd.Exp.need(x, False{}, t, lu)), Exp.nw(x), Out.w(lu), w, Out.w(r),
        exp.need.le(x, False{}, t, lu), hlu)
    case Con{+x, Con{+y, Nil{}}}:
      +tail = Cd.Call.put(Con{y, Nil{}}, f, d, 1n+i, t, r)
      step.le(
        Out.w(Cd.Args.one(Ma.Op.call_arg{}, x, i, t, tail)),
        Nat.add(Exp.nw(x), Nat.add(4n, Exp.rw(x))),
        Out.w(tail), Call.w(Con{y, Nil{}}), Out.w(r),
        args.one.le(Ma.Op.call_arg{}, x, i, t, tail),
        call.put.le(Con{y, Nil{}}, f, d, 1n+i, t, r))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +tail = Cd.Call.put(Con{z, rest}, f, d, 2n+i, t, r)
      step.le(
        Out.w(Cd.Args.two(Ma.Op.call_arg_two{}, x, y, i, t, tail)),
        Nat.add(Exp.nw(x), Nat.add(Exp.nw(y), Nat.add(4n, Nat.add(Exp.rw(x), Exp.rw(y))))),
        Out.w(tail), Call.w(Con{z, rest}), Out.w(r),
        args.two.le(Ma.Op.call_arg_two{}, x, y, i, t, tail),
        call.put.le(Con{z, rest}, f, d, 2n+i, t, r))

def Exps.nw(es: List<&2, Nt.Exp>) -> Nat:
  match es:
    case Nil{}:
      0n
    case Con{e, rest}:
      Nat.add(Exp.nw(e), Exps.nw(rest))

def exps.need.le(es: List<&2, Nt.Exp>, +t: Nat, +r: Cd.Out) ->
  {Nat.is_le(Out.w(Cd.Exps.need(es, t, r)), Nat.add(Exps.nw(es), Out.w(r))) == True{} : Bool}:
  match es:
    case Nil{}:
      K.le.refl(Out.w(r))
    case Con{+e, +rest}:
      +tail = Cd.Exps.need(rest, Cd.Exp.next(e, False{}, t), r)
      step.le(Out.w(Cd.Exp.need(e, False{}, t, tail)), Exp.nw(e), Out.w(tail), Exps.nw(rest), Out.w(r),
        exp.need.le(e, False{}, t, tail), exps.need.le(rest, Cd.Exp.next(e, False{}, t), r))

def Fields.w(es: List<&2, Nt.Exp>) -> Nat:
  match es:
    case Nil{}:
      0n
    case Con{x, Nil{}}:
      Nat.add(4n, Exp.rw(x))
    case Con{x, Con{y, rest}}:
      Nat.add(Nat.add(4n, Nat.add(Exp.rw(x), Exp.rw(y))), Fields.w(rest))

def fields.put.le(es: List<&2, Nt.Exp>, +i: Nat, +t: Nat, +r: Cd.Out) ->
  {Nat.is_le(Out.w(Cd.Fields.put(es, i, t, r)), Nat.add(Fields.w(es), Out.w(r))) == True{} : Bool}:
  match es:
    case Nil{}:
      K.le.refl(Out.w(r))
    case Con{+x, Nil{}}:
      ins.le.x(Ma.Op.cell{}, Cd.Exp.ref(x, False{}, t), Exp.rw(x), 0, Cd.Word32.k{U32.from_nat(i)}, r, exp.ref.w(x, False{}, t))
    case Con{+x, Con{+y, +rest}}:
      +u = Cd.Exp.next(x, False{}, t)
      +v = Cd.Exp.next(y, False{}, u)
      +tail = Cd.Fields.put(rest, 2n+i, v, r)
      step.le(
        Out.w(Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, tail)),
        Nat.add(4n, Nat.add(Exp.rw(x), Exp.rw(y))), Out.w(tail), Fields.w(rest), Out.w(r),
        ins.le.xy(Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), Exp.rw(x), Exp.rw(y), 0, Cd.Word32.k{U32.from_nat(i)}, tail,
          exp.ref.w(x, False{}, t), exp.ref.w(y, False{}, u)),
        fields.put.le(rest, 2n+i, v, r))

def Cell.fields.w(t: Nt.Cell, +es: List<&2, Nt.Exp>) -> Nat:
  match t es:
    case Nt.Cell.pair{Bk.Quan.Q0{}} Con{+x, Con{+y, Nil{}}}:
      Nat.add(Exp.nw(x), Nat.add(Exp.nw(y), Nat.add(Nat.add(4n, Exp.rw(y)), Nat.add(4n, Exp.rw(x)))))
    case _ Con{+x, Con{+y, Nil{}}}:
      Nat.add(Exp.nw(x), Nat.add(Exp.nw(y), Nat.add(4n, Nat.add(Exp.rw(x), Exp.rw(y)))))
    case _ +es0:
      Nat.add(Exps.nw(es0), Fields.w(es0))

def cell.fields.two.le(+x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out) ->
  {Nat.is_le(Out.w(Cd.Exp.need(x, True{}, i, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, i), Cd.Exp.next(x, True{}, i),
    Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, i), Cd.Exp.next(x, True{}, i)), 0n, r)))),
    Nat.add(Nat.add(Exp.nw(x), Nat.add(Exp.nw(y), Nat.add(4n, Nat.add(Exp.rw(x), Exp.rw(y))))), Out.w(r))) == True{} : Bool}:
  +u = Cd.Exp.next(x, True{}, i)
  +ok = Cd.Exp.ok2(x, True{}, i)
  +p = Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r)
  +q = Cd.Exp.need(y, ok, u, p)
  +w = Nat.add(4n, Nat.add(Exp.rw(x), Exp.rw(y)))
  +hq = step.le(Out.w(q), Exp.nw(y), Out.w(p), w, Out.w(r),
    exp.need.le(y, ok, u, p),
    ins.le.xy(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), Exp.rw(x), Exp.rw(y), 0, Cd.Word32.k{0}, r,
      exp.ref.w(x, True{}, i), exp.ref.w(y, ok, u)))
  step.le(Out.w(Cd.Exp.need(x, True{}, i, q)), Exp.nw(x), Out.w(q), Nat.add(Exp.nw(y), w), Out.w(r),
    exp.need.le(x, True{}, i, q), hq)

def cell.fields.gen.le(+es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out) ->
  {Nat.is_le(Out.w(Cd.Exps.need(es, i, Cd.Fields.put(es, 0n, i, r))),
    Nat.add(Nat.add(Exps.nw(es), Fields.w(es)), Out.w(r))) == True{} : Bool}:
  +fp = Cd.Fields.put(es, 0n, i, r)
  step.le(Out.w(Cd.Exps.need(es, i, fp)), Exps.nw(es), Out.w(fp), Fields.w(es), Out.w(r),
    exps.need.le(es, i, fp), fields.put.le(es, 0n, i, r))

def cell.fields.le(t: Nt.Cell, es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out) ->
  {Nat.is_le(Out.w(Cd.Cell.fields(t, es, i, r)), Nat.add(Cell.fields.w(t, es), Out.w(r))) == True{} : Bool}:
  match t es:
    case Nt.Cell.pair{Bk.Quan.Q0{}} Con{+x, Con{+y, Nil{}}}:
      +u = Cd.Exp.next(x, False{}, i)
      +p1 = Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r)
      +p2 = Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, p1)
      +q = Cd.Exp.need(y, True{}, u, p2)
      +w = Nat.add(Nat.add(4n, Exp.rw(y)), Nat.add(4n, Exp.rw(x)))
      +hp2 = step.le(Out.w(p2), Nat.add(4n, Exp.rw(y)), Out.w(p1), Nat.add(4n, Exp.rw(x)), Out.w(r),
        ins.le.x(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Exp.rw(y), 0, Cd.Word32.k{1}, p1, exp.ref.w(y, True{}, u)),
        ins.le.reg.y(Ma.Op.store{}, 8, Cd.Exp.ref(x, False{}, i), Exp.rw(x), 0, Cd.Word32.k{0}, r, exp.ref.w(x, False{}, i)))
      +hq = step.le(Out.w(q), Exp.nw(y), Out.w(p2), w, Out.w(r), exp.need.le(y, True{}, u, p2), hp2)
      step.le(Out.w(Cd.Exp.need(x, False{}, i, q)), Exp.nw(x), Out.w(q), Nat.add(Exp.nw(y), w), Out.w(r),
        exp.need.le(x, False{}, i, q), hq)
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
      cell.fields.gen.le(Nil{}, i, r)
    case Nt.Cell.pair{Bk.Quan.Q0{}} Con{x, Nil{}}:
      cell.fields.gen.le(Con{x, Nil{}}, i, r)
    case Nt.Cell.pair{Bk.Quan.Q0{}} Con{x, Con{y, Con{z, rest}}}:
      cell.fields.gen.le(Con{x, Con{y, Con{z, rest}}}, i, r)
    case Nt.Cell.pair{Bk.Quan.Q1{}} Nil{}:
      cell.fields.gen.le(Nil{}, i, r)
    case Nt.Cell.pair{Bk.Quan.Q1{}} Con{x, Nil{}}:
      cell.fields.gen.le(Con{x, Nil{}}, i, r)
    case Nt.Cell.pair{Bk.Quan.Q1{}} Con{x, Con{y, Con{z, rest}}}:
      cell.fields.gen.le(Con{x, Con{y, Con{z, rest}}}, i, r)
    case Nt.Cell.pair{Bk.Quan.Q2{}} Nil{}:
      cell.fields.gen.le(Nil{}, i, r)
    case Nt.Cell.pair{Bk.Quan.Q2{}} Con{x, Nil{}}:
      cell.fields.gen.le(Con{x, Nil{}}, i, r)
    case Nt.Cell.pair{Bk.Quan.Q2{}} Con{x, Con{y, Con{z, rest}}}:
      cell.fields.gen.le(Con{x, Con{y, Con{z, rest}}}, i, r)
    case Nt.Cell.ctor{_, _} Nil{}:
      cell.fields.gen.le(Nil{}, i, r)
    case Nt.Cell.ctor{_, _} Con{x, Nil{}}:
      cell.fields.gen.le(Con{x, Nil{}}, i, r)
    case Nt.Cell.ctor{_, _} Con{x, Con{y, Con{z, rest}}}:
      cell.fields.gen.le(Con{x, Con{y, Con{z, rest}}}, i, r)
    case Nt.Cell.con{} Nil{}:
      cell.fields.gen.le(Nil{}, i, r)
    case Nt.Cell.con{} Con{x, Nil{}}:
      cell.fields.gen.le(Con{x, Nil{}}, i, r)
    case Nt.Cell.con{} Con{x, Con{y, Con{z, rest}}}:
      cell.fields.gen.le(Con{x, Con{y, Con{z, rest}}}, i, r)
    case Nt.Cell.fun{} Nil{}:
      cell.fields.gen.le(Nil{}, i, r)
    case Nt.Cell.fun{} Con{x, Nil{}}:
      cell.fields.gen.le(Con{x, Nil{}}, i, r)
    case Nt.Cell.fun{} Con{x, Con{y, Con{z, rest}}}:
      cell.fields.gen.le(Con{x, Con{y, Con{z, rest}}}, i, r)
    case Nt.Cell.exp{} Nil{}:
      cell.fields.gen.le(Nil{}, i, r)
    case Nt.Cell.exp{} Con{x, Nil{}}:
      cell.fields.gen.le(Con{x, Nil{}}, i, r)
    case Nt.Cell.exp{} Con{x, Con{y, Con{z, rest}}}:
      cell.fields.gen.le(Con{x, Con{y, Con{z, rest}}}, i, r)
    case Nt.Cell.frame{} Nil{}:
      cell.fields.gen.le(Nil{}, i, r)
    case Nt.Cell.frame{} Con{x, Nil{}}:
      cell.fields.gen.le(Con{x, Nil{}}, i, r)
    case Nt.Cell.frame{} Con{x, Con{y, Con{z, rest}}}:
      cell.fields.gen.le(Con{x, Con{y, Con{z, rest}}}, i, r)

def Cell.w(t: Nt.Cell, es: List<&2, Nt.Exp>) -> Nat:
  Nat.add(Cell.fields.w(t, es), 8n)

def cell.put.le(+t: Nt.Cell, +es: List<&2, Nt.Exp>, +n: Nat, +r: Cd.Out) ->
  {Nat.is_le(Out.w(Cd.Cell.put(t, es, n, r)), Nat.add(Cell.w(t, es), Out.w(r))) == True{} : Bool}:
  +g = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(t), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(t, False{}, True{})}, n, r)
  step.le(Out.w(Cd.Cell.fields(t, es, n, g)), Cell.fields.w(t, es), Out.w(g), 8n, Out.w(r),
    cell.fields.le(t, es, n, g),
    give.le.xy(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(t), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(t, False{}, True{})}, 2n, 2n, n, r, {==}, {==}))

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
      Nat.add(Exp.nw(a), Nat.add(Exp.nw(e), Nat.add(Nat.add(4n, Nat.add(Exp.rw(a), Exp.rw(e))), Ins.w(d))))
    case Nt.Ins.set{_, +e, d}:
      Nat.add(Exp.nw(e), Nat.add(Nat.add(4n, Exp.rw(e)), Ins.w(d)))
    case Nt.Ins.put{+a, +x, +e, d}:
      Nat.add(Exp.nw(a), Nat.add(Exp.nw(x), Nat.add(Nat.add(4n, Nat.add(Exp.rw(a), Exp.rw(x))), Nat.add(Exp.nw(e), Nat.add(Nat.add(4n, Exp.rw(e)), Ins.w(d))))))
    case Nt.Ins.grow{e, d}:
      Nat.add(Exp.nw(e), Nat.add(60n, Ins.w(d)))
    case Nt.Ins.flat_get{+e, d}:
      Nat.add(Exp.nw(e), Nat.add(Nat.add(4n, Exp.rw(e)), Ins.w(d)))
    case Nt.Ins.flat_set{+a, +e, d}:
      Nat.add(Exp.nw(a), Nat.add(Exp.nw(e), Nat.add(Nat.add(4n, Nat.add(Exp.rw(a), Exp.rw(e))), Ins.w(d))))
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
  {Nat.is_le(Out.w(Cd.Ins.code(c, n, r)), Nat.add(Ins.w(c), Out.w(r))) == True{} : Bool}:
  match c:
    case Nt.Ins.let{+e, +d}:
      +cd = Cd.Ins.code(d, 1n+n, r)
      step.le(Out.w(Cd.Exp.put(e, n, n, cd)), Exp.w(e), Out.w(cd), Ins.w(d), Out.w(r),
        exp.put.le(e, n, n, cd), ins.code.le(d, 1n+n, r))
    case Nt.Ins.if{+o, +x, +y, +a, +b}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +m = Cd.Ins.code(b, n, r)
      +h = Cd.Ins.code(a, n, m)
      +q = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
      +p = Cd.Exp.need(y, ok, u, q)
      +tw = Test.w(o, Exp.rw(x), Exp.rw(y))
      +hh = step.le(Out.w(h), Ins.w(a), Out.w(m), Ins.w(b), Out.w(r), ins.code.le(a, n, m), ins.code.le(b, n, r))
      +hq = step.le(Out.w(q), tw, Out.w(h), Nat.add(Ins.w(a), Ins.w(b)), Out.w(r),
        test.put.le(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u), Exp.rw(x), Exp.rw(y), Cd.Out.count(h), Cd.Out.count(m), h,
          exp.ref.w(x, True{}, n), exp.ref.w(y, ok, u)), hh)
      +hp = step.le(Out.w(p), Exp.nw(y), Out.w(q), Nat.add(tw, Nat.add(Ins.w(a), Ins.w(b))), Out.w(r),
        exp.need.le(y, ok, u, q), hq)
      step.le(Out.w(Cd.Exp.need(x, True{}, n, p)), Exp.nw(x), Out.w(p),
        Nat.add(Exp.nw(y), Nat.add(tw, Nat.add(Ins.w(a), Ins.w(b)))), Out.w(r),
        exp.need.le(x, True{}, n, p), hp)
    case Nt.Ins.cell{+t, +es, +d}:
      +cd = Cd.Ins.code(d, 1n+n, r)
      step.le(Out.w(Cd.Cell.put(t, es, n, cd)), Cell.w(t, es), Out.w(cd), Ins.w(d), Out.w(r),
        cell.put.le(t, es, n, cd), ins.code.le(d, 1n+n, r))
    case Nt.Ins.call{+u, +es, +d}:
      +cd = Cd.Ins.code(d, 1n+n, r)
      step.le(Out.w(Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, n, 0n, n, cd)),
        Call.w(es), Out.w(cd), Ins.w(d), Out.w(r),
        call.put.le(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, n, 0n, n, cd), ins.code.le(d, 1n+n, r))
    case Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +q = Cd.Ins.code(d, 1n+n, r)
      +ret = Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q)
      +tst = Cd.Test(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q), ret)
      +m = Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{f}}, Cd.Word32.k{0}}, n, 0n, n, tst)
      +go = Cd.Go(Cd.Out.count(q), m)
      +h = Cd.Exp.put(a, n, n, go)
      +st = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
      +p = Cd.Exp.need(y, ok, u, st)
      +tw = Test.w(o, Exp.rw(x), Exp.rw(y))
      +hret = step.le(Out.w(ret), 6n, Out.w(q), Ins.w(d), Out.w(r),
        ins.le.x(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), 2n, 0, Cd.Word32.k{0}, q, ref.w.le(Cd.Wd.ref(Nt.Status.none()))),
        ins.code.le(d, 1n+n, r))
      +htst = step.le(Out.w(tst), 6n, Out.w(ret), Nat.add(6n, Ins.w(d)), Out.w(r),
        ins.le.loc.y(Ma.Op.eq{}, n, Cd.None64(), 2n, 0, Cd.Far(Cd.Out.count(q), ret), ret, {==}), hret)
      +hm = step.le(Out.w(m), Call.w(es), Out.w(tst), Nat.add(12n, Ins.w(d)), Out.w(r),
        call.put.le(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{f}}, Cd.Word32.k{0}}, n, 0n, n, tst), htst)
      +hgo = step.le(Out.w(go), 4n, Out.w(m), Nat.add(Call.w(es), Nat.add(12n, Ins.w(d))), Out.w(r),
        go.le4(Cd.Out.count(q), m), hm)
      +hh = step.le(Out.w(h), Exp.w(a), Out.w(go), Nat.add(4n, Nat.add(Call.w(es), Nat.add(12n, Ins.w(d)))), Out.w(r),
        exp.put.le(a, n, n, go), hgo)
      +hst = step.le(Out.w(st), tw, Out.w(h), Nat.add(Exp.w(a), Nat.add(4n, Nat.add(Call.w(es), Nat.add(12n, Ins.w(d))))), Out.w(r),
        test.put.le(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u), Exp.rw(x), Exp.rw(y), Cd.Out.count(h), Cd.Out.count(m), h,
          exp.ref.w(x, True{}, n), exp.ref.w(y, ok, u)), hh)
      +hp = step.le(Out.w(p), Exp.nw(y), Out.w(st), Nat.add(tw, Nat.add(Exp.w(a), Nat.add(4n, Nat.add(Call.w(es), Nat.add(12n, Ins.w(d)))))), Out.w(r),
        exp.need.le(y, ok, u, st), hst)
      step.le(Out.w(Cd.Exp.need(x, True{}, n, p)), Exp.nw(x), Out.w(p),
        Nat.add(Exp.nw(y), Nat.add(tw, Nat.add(Exp.w(a), Nat.add(4n, Nat.add(Call.w(es), Nat.add(12n, Ins.w(d))))))), Out.w(r),
        exp.need.le(x, True{}, n, p), hp)
    case Nt.Ins.store{+a, +i, +e, +d}:
      +u = Cd.Exp.next(a, False{}, n)
      +cd = Cd.Ins.code(d, n, r)
      +put = Cd.Put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, n), Cd.Exp.ref(e, True{}, u), i, cd)
      +p = Cd.Exp.need(e, True{}, u, put)
      +w = Nat.add(4n, Nat.add(Exp.rw(a), Exp.rw(e)))
      +hput = step.le(Out.w(put), w, Out.w(cd), Ins.w(d), Out.w(r),
        ins.le.xy(Ma.Op.store{}, Cd.Exp.ref(a, False{}, n), Cd.Exp.ref(e, True{}, u), Exp.rw(a), Exp.rw(e), 0, Cd.Word32.k{U32.from_nat(i)}, cd,
          exp.ref.w(a, False{}, n), exp.ref.w(e, True{}, u)),
        ins.code.le(d, n, r))
      +hp = step.le(Out.w(p), Exp.nw(e), Out.w(put), Nat.add(w, Ins.w(d)), Out.w(r),
        exp.need.le(e, True{}, u, put), hput)
      step.le(Out.w(Cd.Exp.need(a, False{}, n, p)), Exp.nw(a), Out.w(p), Nat.add(Exp.nw(e), Nat.add(w, Ins.w(d))), Out.w(r),
        exp.need.le(a, False{}, n, p), hp)
    case Nt.Ins.set{+i, +e, +d}:
      +cd = Cd.Ins.code(d, n, r)
      +rg = Cd.Reg.put(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, n), cd)
      +w = Nat.add(4n, Exp.rw(e))
      +hrg = step.le(Out.w(rg), w, Out.w(cd), Ins.w(d), Out.w(r),
        ins.le.x(Ma.Op.set{}, Cd.Exp.ref(e, True{}, n), Exp.rw(e), 0, Cd.Word32.k{U32.add(8, U32.from_nat(i))}, cd,
          exp.ref.w(e, True{}, n)),
        ins.code.le(d, n, r))
      step.le(Out.w(Cd.Exp.need(e, True{}, n, rg)), Exp.nw(e), Out.w(rg), Nat.add(w, Ins.w(d)), Out.w(r),
        exp.need.le(e, True{}, n, rg), hrg)
    case Nt.Ins.put{+a, +x, +e, +d}:
      +u = Cd.Exp.next(a, True{}, n)
      +ok = Cd.Exp.ok2(a, True{}, n)
      +cd = Cd.Ins.code(d, n, r)
      +pt = Cd.Put(Ma.Op.put{}, Cd.Ref.local{n}, Cd.Exp.ref(e, True{}, 1n+n), 0n, cd)
      +ne = Cd.Exp.need(e, True{}, 1n+n, pt)
      +gv = Cd.Give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(x, ok, u), n, ne)
      +nx = Cd.Exp.need(x, ok, u, gv)
      +w1 = Nat.add(4n, Nat.add(Exp.rw(a), Exp.rw(x)))
      +w2 = Nat.add(4n, Exp.rw(e))
      +hpt = step.le(Out.w(pt), w2, Out.w(cd), Ins.w(d), Out.w(r),
        ins.le.loc.y(Ma.Op.put{}, n, Cd.Exp.ref(e, True{}, 1n+n), Exp.rw(e), 0, Cd.Word32.k{0}, cd, exp.ref.w(e, True{}, 1n+n)),
        ins.code.le(d, n, r))
      +hne = step.le(Out.w(ne), Exp.nw(e), Out.w(pt), Nat.add(w2, Ins.w(d)), Out.w(r),
        exp.need.le(e, True{}, 1n+n, pt), hpt)
      +hgv = step.le(Out.w(gv), w1, Out.w(ne), Nat.add(Exp.nw(e), Nat.add(w2, Ins.w(d))), Out.w(r),
        give.le.xy(Ma.Op.add{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(x, ok, u), Exp.rw(a), Exp.rw(x), n, ne,
          exp.ref.w(a, True{}, n), exp.ref.w(x, ok, u)), hne)
      +hnx = step.le(Out.w(nx), Exp.nw(x), Out.w(gv), Nat.add(w1, Nat.add(Exp.nw(e), Nat.add(w2, Ins.w(d)))), Out.w(r),
        exp.need.le(x, ok, u, gv), hgv)
      step.le(Out.w(Cd.Exp.need(a, True{}, n, nx)), Exp.nw(a), Out.w(nx),
        Nat.add(Exp.nw(x), Nat.add(w1, Nat.add(Exp.nw(e), Nat.add(w2, Ins.w(d))))), Out.w(r),
        exp.need.le(a, True{}, n, nx), hnx)
    case Nt.Ins.grow{+e, +d}:
      +cd = Cd.Ins.code(d, 1n+n, r)
      +gr = Cd.Grow.put(1, Cd.Exp.ref(e, False{}, n), n, 1n+n, cd)
      +hgr = step.le(Out.w(gr), 60n, Out.w(cd), Ins.w(d), Out.w(r),
        grow.put.le(1, Cd.Exp.ref(e, False{}, n), n, 1n+n, cd), ins.code.le(d, 1n+n, r))
      step.le(Out.w(Cd.Exp.need(e, False{}, n, gr)), Exp.nw(e), Out.w(gr), Nat.add(60n, Ins.w(d)), Out.w(r),
        exp.need.le(e, False{}, n, gr), hgr)
    case Nt.Ins.flat_get{+e, +d}:
      +cd = Cd.Ins.code(d, 1n+n, r)
      +fg = Cd.Give(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, n, cd)
      +w = Nat.add(4n, Exp.rw(e))
      +hfg = step.le(Out.w(fg), w, Out.w(cd), Ins.w(d), Out.w(r),
        give.le.x(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, n), Exp.rw(e), n, cd, exp.ref.w(e, True{}, n)),
        ins.code.le(d, 1n+n, r))
      step.le(Out.w(Cd.Exp.need(e, True{}, n, fg)), Exp.nw(e), Out.w(fg), Nat.add(w, Ins.w(d)), Out.w(r),
        exp.need.le(e, True{}, n, fg), hfg)
    case Nt.Ins.flat_set{+a, +e, +d}:
      +u = Cd.Exp.next(a, True{}, n)
      +ok = Cd.Exp.ok2(a, True{}, n)
      +cd = Cd.Ins.code(d, n, r)
      +fs = Cd.Put(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(e, ok, u), 0n, cd)
      +p = Cd.Exp.need(e, ok, u, fs)
      +w = Nat.add(4n, Nat.add(Exp.rw(a), Exp.rw(e)))
      +hfs = step.le(Out.w(fs), w, Out.w(cd), Ins.w(d), Out.w(r),
        ins.le.xy(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(e, ok, u), Exp.rw(a), Exp.rw(e), 0, Cd.Word32.k{0}, cd,
          exp.ref.w(a, True{}, n), exp.ref.w(e, ok, u)),
        ins.code.le(d, n, r))
      +hp = step.le(Out.w(p), Exp.nw(e), Out.w(fs), Nat.add(w, Ins.w(d)), Out.w(r),
        exp.need.le(e, ok, u, fs), hfs)
      step.le(Out.w(Cd.Exp.need(a, True{}, n, p)), Exp.nw(a), Out.w(p), Nat.add(Exp.nw(e), Nat.add(w, Ins.w(d))), Out.w(r),
        exp.need.le(a, True{}, n, p), hp)
    case Nt.Ins.flat_grow{+e, +d}:
      +cd = Cd.Ins.code(d, 1n+n, r)
      +gr = Cd.Grow.put(2, Cd.Exp.ref(e, False{}, n), n, 1n+n, cd)
      +hgr = step.le(Out.w(gr), 60n, Out.w(cd), Ins.w(d), Out.w(r),
        grow.put.le(2, Cd.Exp.ref(e, False{}, n), n, 1n+n, cd), ins.code.le(d, 1n+n, r))
      step.le(Out.w(Cd.Exp.need(e, False{}, n, gr)), Exp.nw(e), Out.w(gr), Nat.add(60n, Ins.w(d)), Out.w(r),
        exp.need.le(e, False{}, n, gr), hgr)
    case Nt.Ins.jump{f, es}:
      jump.put.le(es, Cd.Word32.fn{f}, 0n, n, r)
    case Nt.Ins.goto{e, +es}:
      goto.put.le(es, e, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Exp, es))}, 0n, n, r)
    case Nt.Ins.ret{+e}:
      +pt = Cd.Put(Ma.Op.return{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0n, r)
      step.le(Out.w(Cd.Exp.need(e, True{}, n, pt)), Exp.nw(e), Out.w(pt), Nat.add(4n, Exp.rw(e)), Out.w(r),
        exp.need.le(e, True{}, n, pt),
        ins.le.x(Ma.Op.return{}, Cd.Exp.ref(e, True{}, n), Exp.rw(e), 0, Cd.Word32.k{0}, r, exp.ref.w(e, True{}, n)))
    case Nt.Ins.trap{}:
      ins.le4(Ma.Op.host{}, 0, Cd.Word32.k{6}, r)

def Fun.w(f: Nt.Fun) -> Nat:
  match f:
    case Nt.Fun{_, _, c}:
      1n+Ins.w(c)

def fun.w.le(f: Nt.Fun) ->
  {Nat.is_le(Body.len(Cd.Fun.body(f)), Fun.w(f)) == True{} : Bool}:
  match f:
    case Nt.Fun{+g, +n, +c}:
      +o = Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}})
      %Equal.sym(Nat, Body.len(Cd.Out.body(o, g, n)), 1n+Out.w(o), out.body.len(o, g, n)) :
        {Nat.is_le(_, 1n+Ins.w(c)) == True{} : Bool}
      %K.add.zero(Ins.w(c)) : {Nat.is_le(Out.w(o), _) == True{} : Bool}
      ins.code.le(c, n, Cd.Out{0, n, Nil{}})

def Funs.w(fs: List<&2, Nt.Fun>) -> Nat:
  match fs:
    case Nil{}:
      0n
    case Con{f, rest}:
      Nat.add(Fun.w(f), Funs.w(rest))

def funs.w.le(fs: List<&2, Nt.Fun>) ->
  {Nat.is_le(Bodies.len(Ls.Funs.bodies(fs, Nil{})), Funs.w(fs)) == True{} : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      %Equal.sym(Nat,
        Bodies.len(Con{Cd.Fun.body(f), Ls.Funs.bodies(rest, Nil{})}),
        Nat.add(Body.len(Cd.Fun.body(f)), Bodies.len(Ls.Funs.bodies(rest, Nil{}))),
        bodies.len.con(Cd.Fun.body(f), Ls.Funs.bodies(rest, Nil{}))) :
        {Nat.is_le(_, Nat.add(Fun.w(f), Funs.w(rest))) == True{} : Bool}
      le.add.pair(
        Body.len(Cd.Fun.body(f)), Fun.w(f),
        Bodies.len(Ls.Funs.bodies(rest, Nil{})), Funs.w(rest),
        fun.w.le(f), funs.w.le(rest))

# Runtime bound
# -------------

def rt.len.bound(+y: Rt.Layout) ->
  {Nat.is_le(Funs.w(Rt.Runtime.funs.of(y)), 50000n) == True{} : Bool}:
  {==}

def rt.len.le(+y: Rt.Layout) ->
  {Nat.is_le(Bodies.len(Ls.Funs.bodies(Rt.Runtime.funs.of(y), Nil{})), 50000n) == True{} : Bool}:
  K.le.trans(
    Bodies.len(Ls.Funs.bodies(Rt.Runtime.funs.of(y), Nil{})),
    Funs.w(Rt.Runtime.funs.of(y)),
    50000n,
    funs.w.le(Rt.Runtime.funs.of(y)),
    rt.len.bound(y))
