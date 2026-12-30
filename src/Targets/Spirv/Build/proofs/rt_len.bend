# SPIR-V Build: unified O(size) word- and label-count bounds for Native functions
# ===============================================================================
#
# Parameterized by +a: Nat:
#   a = 1n counts all words (Body.len / Bodies.len, runtime <= 50000)
#   a = 0n counts only label-bearing words (Body.labs / Bodies.labs, runtime <= 2000)
# Never unfolds Cd.Ins.code on concrete runtime functions.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../Machine/impl.bend as Ma
import ../../Code/impl.bend as Cd
import ../../Link/spec.bend as Ls

# Parameterized word/label measure on SPIR-V Code
# -----------------------------------------------

def W32.m(a: Nat, w: Cd.Word32) -> Nat:
  match w:
    case Cd.Word32.label{_}:
      1n
    case Cd.Word32.high{_, _}:
      1n
    case _:
      a

def Ws.m(+a: Nat, ws: List<&2, Cd.Word32>) -> Nat:
  match ws:
    case Nil{}:
      0n
    case Con{w, rest}:
      Nat.add(W32.m(a, w), Ws.m(a, rest))

def Body.m(+a: Nat, b: Cd.Body) -> Nat:
  match b:
    case Cd.Body{_, _, _, ws}:
      Ws.m(a, ws)

def Bodies.m(+a: Nat, bs: List<&2, Cd.Body>) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{Cd.Body{_, _, _, ws}, rest}:
      Nat.add(Ws.m(a, ws), Bodies.m(a, rest))

def Ref.m(+a: Nat, r: Cd.Ref) -> Nat:
  match r:
    case Cd.Ref.const{lo, hi}:
      Nat.add(W32.m(a, lo), W32.m(a, hi))
    case _:
      0n

def Mode.m(+a: Nat, m: Cd.Mode) -> Nat:
  match m:
    case Cd.Mode{_, _, _, ks}:
      Ws.m(a, ks)

def Instr.m(+a: Nat, i: Cd.Instr) -> Nat:
  match i:
    case Cd.Instr{_, x, y, _, d}:
      Nat.add(Nat.mul(3n, a), Nat.add(W32.m(a, d), Nat.add(Ref.m(a, x), Ref.m(a, y))))

def Instrs.m(+a: Nat, ins: List<&2, Cd.Instr>) -> Nat:
  match ins:
    case Nil{}:
      0n
    case Con{i, rest}:
      Nat.add(Instr.m(a, i), Instrs.m(a, rest))

def Out.m(+a: Nat, o: Cd.Out) -> Nat:
  match o:
    case Cd.Out{_, _, xs}:
      Instrs.m(a, xs)

def Step.m(+a: Nat, st: Cd.Step) -> Nat:
  match st:
    case Cd.Step.need{_, x, y}:
      Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, x), Ref.m(a, y)))
    case Cd.Step.hit{_, x, y}:
      Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, x), Ref.m(a, y)))

def Steps.m(+a: Nat, ss: List<&2, Cd.Step>) -> Nat:
  match ss:
    case Nil{}:
      0n
    case Con{s, rest}:
      Nat.add(Step.m(a, s), Steps.m(a, rest))

def Calc.m(+a: Nat, c: Cd.Calc) -> Nat:
  match c:
    case Cd.Calc{_, x, y}:
      Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, x), Ref.m(a, y)))
    case Cd.Calc.two{_, x, y, _, z}:
      Nat.add(Nat.mul(8n, a), Nat.add(Ref.m(a, x), Nat.add(Ref.m(a, y), Ref.m(a, z))))

# Word-length specialization (a = 1n)
# -----------------------------------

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

def Ref.w(r: Cd.Ref) -> Nat:
  Ref.m(1n, r)

def Out.w(o: Cd.Out) -> Nat:
  Out.m(1n, o)

def w32.m.one(w: Cd.Word32) -> {W32.m(1n, w) == 1n : Nat}:
  match w:
    case Cd.Word32.k{_}:
      {==}
    case Cd.Word32.fn{_}:
      {==}
    case Cd.Word32.label{_}:
      {==}
    case Cd.Word32.high{_, _}:
      {==}

def ws.m.one(ws: List<&2, Cd.Word32>) -> {Ws.m(1n, ws) == List.length(&2, Cd.Word32, ws) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +rest}:
      Equal.trans(Nat, Nat.add(W32.m(1n, w), Ws.m(1n, rest)), Nat.add(1n, Ws.m(1n, rest)), 1n+List.length(&2, Cd.Word32, rest),
        Equal.cong(Nat, Nat, z => Nat.add(z, Ws.m(1n, rest)), W32.m(1n, w), 1n, w32.m.one(w)),
        Equal.cong(Nat, Nat, z => 1n+z, Ws.m(1n, rest), List.length(&2, Cd.Word32, rest), ws.m.one(rest)))

def body.m.one(b: Cd.Body) -> {Body.m(1n, b) == Body.len(b) : Nat}:
  match b:
    case Cd.Body{_, _, _, +ws}:
      ws.m.one(ws)

def bodies.m.one(bs: List<&2, Cd.Body>) -> {Bodies.m(1n, bs) == Bodies.len(bs) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      Equal.trans(Nat, Nat.add(Ws.m(1n, ws), Bodies.m(1n, rest)),
        Nat.add(List.length(&2, Cd.Word32, ws), Bodies.m(1n, rest)),
        Nat.add(List.length(&2, Cd.Word32, ws), Bodies.len(rest)),
        Equal.cong(Nat, Nat, z => Nat.add(z, Bodies.m(1n, rest)), Ws.m(1n, ws), List.length(&2, Cd.Word32, ws), ws.m.one(ws)),
        Equal.cong(Nat, Nat, z => Nat.add(List.length(&2, Cd.Word32, ws), z), Bodies.m(1n, rest), Bodies.len(rest), bodies.m.one(rest)))

# Exact homomorphisms on Cd.Out / Cd.Instrs / Cd.Steps / Cd.Calc
# --------------------------------------------------------------

def bodies.m.con(+a: Nat, b: Cd.Body, +rest: List<&2, Cd.Body>) ->
  {Bodies.m(a, Con{b, rest}) == Nat.add(Body.m(a, b), Bodies.m(a, rest)) : Nat}:
  match b:
    case Cd.Body{_, _, _, _}:
      {==}

def ws.m.app(+a: Nat, xs: List<&2, Cd.Word32>, +ys: List<&2, Cd.Word32>) ->
  {Ws.m(a, List.append(&2, Cd.Word32, xs, ys)) == Nat.add(Ws.m(a, xs), Ws.m(a, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+w, +rest}:
      Equal.trans(Nat,
        Nat.add(W32.m(a, w), Ws.m(a, List.append(&2, Cd.Word32, rest, ys))),
        Nat.add(W32.m(a, w), Nat.add(Ws.m(a, rest), Ws.m(a, ys))),
        Nat.add(Nat.add(W32.m(a, w), Ws.m(a, rest)), Ws.m(a, ys)),
        Equal.cong(Nat, Nat, z => Nat.add(W32.m(a, w), z), Ws.m(a, List.append(&2, Cd.Word32, rest, ys)), Nat.add(Ws.m(a, rest), Ws.m(a, ys)), ws.m.app(a, rest, ys)),
        Equal.sym(Nat, Nat.add(Nat.add(W32.m(a, w), Ws.m(a, rest)), Ws.m(a, ys)), Nat.add(W32.m(a, w), Nat.add(Ws.m(a, rest), Ws.m(a, ys))), K.add.assoc(W32.m(a, w), Ws.m(a, rest), Ws.m(a, ys))))

def ws.m.rev(+a: Nat, xs: List<&2, Cd.Word32>, +acc: List<&2, Cd.Word32>) ->
  {Ws.m(a, List.reverse.go(&2, Cd.Word32, xs, acc)) == Nat.add(Ws.m(a, xs), Ws.m(a, acc)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+w, +rest}:
      Equal.trans(Nat,
        Ws.m(a, List.reverse.go(&2, Cd.Word32, rest, Con{w, acc})),
        Nat.add(Ws.m(a, rest), Nat.add(W32.m(a, w), Ws.m(a, acc))),
        Nat.add(Nat.add(W32.m(a, w), Ws.m(a, rest)), Ws.m(a, acc)),
        ws.m.rev(a, rest, Con{w, acc}),
        Li.lineq([W32.m(a, w), Ws.m(a, rest), Ws.m(a, acc)],
          Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}},
          Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, {==}))

def ref.mode.m(+a: Nat, r: Cd.Ref, +at: U32) -> {Mode.m(a, Cd.Ref.mode(r, at)) == Ref.m(a, r) : Nat}:
  match r:
    case Cd.Ref.local{_}:
      {==}
    case Cd.Ref.const{+lo, +hi}:
      Equal.cong(Nat, Nat, z => Nat.add(W32.m(a, lo), z), Nat.add(W32.m(a, hi), 0n), W32.m(a, hi), K.add.zero(W32.m(a, hi)))
    case Cd.Ref.cell{_, _}:
      {==}
    case Cd.Ref.reg{_}:
      {==}
    case Cd.Ref.any{}:
      {==}

def mode.words.m(+a: Nat, m: Cd.Mode, +r: List<&2, Cd.Word32>) ->
  {Ws.m(a, Cd.Mode.words(m, r)) == Nat.add(Mode.m(a, m), Ws.m(a, r)) : Nat}:
  match m:
    case Cd.Mode{_, _, _, +ks}:
      ws.m.app(a, ks, r)

def modes.instr.m(+a: Nat, x: Cd.Mode, y: Cd.Mode, +o: U32, +e: U32, +d: Cd.Word32, +r: List<&2, Cd.Word32>) ->
  {Ws.m(a, Cd.Modes.instr(x, y, o, e, d, r)) == Nat.add(Nat.mul(3n, a), Nat.add(W32.m(a, d), Ws.m(a, r))) : Nat}:
  match x y:
    case Cd.Mode{_, _, _, _} Cd.Mode{_, _, _, _}:
      Li.lineq([a, W32.m(a, d), Ws.m(a, r)],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}},
        Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, {==})

def instrs.words.m(+a: Nat, ins: List<&2, Cd.Instr>, +at: U32, +ks: List<&2, Cd.Word32>) ->
  {Ws.m(a, Cd.Instrs.words(ins, at, ks)) == Nat.add(Instrs.m(a, ins), Ws.m(a, ks)) : Nat}:
  match ins:
    case Nil{}:
      Equal.trans(Nat, Ws.m(a, List.reverse.go(&2, Cd.Word32, ks, Nil{})), Nat.add(Ws.m(a, ks), 0n), Ws.m(a, ks),
        ws.m.rev(a, ks, Nil{}), K.add.zero(Ws.m(a, ks)))
    case Con{Cd.Instr{+o, +x, +y, +e, +d}, +rest}:
      +m = Cd.Ref.mode(x, at)
      +a2 = U32.add(at, Cd.Mode.size(m))
      +l = Cd.Ref.mode(y, a2)
      +at2 = U32.sub(U32.add(a2, Cd.Mode.size(l)), 4)
      +ms = Cd.Mode.words(m, Cd.Mode.words(l, Nil{}))
      +ks2 = List.reverse.go(&2, Cd.Word32, ms, ks)
      +tail = Cd.Instrs.words(rest, at2, ks2)
      +el : {Ws.m(a, Cd.Mode.words(l, Nil{})) == Ref.m(a, y) : Nat} =
        Equal.trans(Nat, Ws.m(a, Cd.Mode.words(l, Nil{})), Nat.add(Mode.m(a, l), 0n), Ref.m(a, y),
          mode.words.m(a, l, Nil{}),
          Equal.trans(Nat, Nat.add(Mode.m(a, l), 0n), Mode.m(a, l), Ref.m(a, y), K.add.zero(Mode.m(a, l)), ref.mode.m(a, y, a2)))
      +ems : {Ws.m(a, ms) == Nat.add(Ref.m(a, x), Ref.m(a, y)) : Nat} =
        Equal.trans(Nat, Ws.m(a, ms), Nat.add(Mode.m(a, m), Ws.m(a, Cd.Mode.words(l, Nil{}))), Nat.add(Ref.m(a, x), Ref.m(a, y)),
          mode.words.m(a, m, Cd.Mode.words(l, Nil{})),
          Equal.trans(Nat, Nat.add(Mode.m(a, m), Ws.m(a, Cd.Mode.words(l, Nil{}))),
            Nat.add(Ref.m(a, x), Ws.m(a, Cd.Mode.words(l, Nil{}))), Nat.add(Ref.m(a, x), Ref.m(a, y)),
            Equal.cong(Nat, Nat, z => Nat.add(z, Ws.m(a, Cd.Mode.words(l, Nil{}))), Mode.m(a, m), Ref.m(a, x), ref.mode.m(a, x, at)),
            Equal.cong(Nat, Nat, z => Nat.add(Ref.m(a, x), z), Ws.m(a, Cd.Mode.words(l, Nil{})), Ref.m(a, y), el)))
      +eks2 : {Ws.m(a, ks2) == Nat.add(Nat.add(Ref.m(a, x), Ref.m(a, y)), Ws.m(a, ks)) : Nat} =
        Equal.trans(Nat, Ws.m(a, ks2), Nat.add(Ws.m(a, ms), Ws.m(a, ks)), Nat.add(Nat.add(Ref.m(a, x), Ref.m(a, y)), Ws.m(a, ks)),
          ws.m.rev(a, ms, ks), Equal.cong(Nat, Nat, z => Nat.add(z, Ws.m(a, ks)), Ws.m(a, ms), Nat.add(Ref.m(a, x), Ref.m(a, y)), ems))
      +etail : {Ws.m(a, tail) == Nat.add(Instrs.m(a, rest), Nat.add(Nat.add(Ref.m(a, x), Ref.m(a, y)), Ws.m(a, ks))) : Nat} =
        Equal.trans(Nat, Ws.m(a, tail), Nat.add(Instrs.m(a, rest), Ws.m(a, ks2)),
          Nat.add(Instrs.m(a, rest), Nat.add(Nat.add(Ref.m(a, x), Ref.m(a, y)), Ws.m(a, ks))),
          instrs.words.m(a, rest, at2, ks2),
          Equal.cong(Nat, Nat, z => Nat.add(Instrs.m(a, rest), z), Ws.m(a, ks2), Nat.add(Nat.add(Ref.m(a, x), Ref.m(a, y)), Ws.m(a, ks)), eks2))
      Equal.trans(Nat,
        Ws.m(a, Cd.Modes.instr(m, l, Ma.Op.number(o), e, d, tail)),
        Nat.add(Nat.mul(3n, a), Nat.add(W32.m(a, d), Ws.m(a, tail))),
        Nat.add(Nat.add(Nat.add(Nat.mul(3n, a), Nat.add(W32.m(a, d), Nat.add(Ref.m(a, x), Ref.m(a, y)))), Instrs.m(a, rest)), Ws.m(a, ks)),
        modes.instr.m(a, m, l, Ma.Op.number(o), e, d, tail),
        Equal.trans(Nat,
          Nat.add(Nat.mul(3n, a), Nat.add(W32.m(a, d), Ws.m(a, tail))),
          Nat.add(Nat.mul(3n, a), Nat.add(W32.m(a, d), Nat.add(Instrs.m(a, rest), Nat.add(Nat.add(Ref.m(a, x), Ref.m(a, y)), Ws.m(a, ks))))),
          Nat.add(Nat.add(Nat.add(Nat.mul(3n, a), Nat.add(W32.m(a, d), Nat.add(Ref.m(a, x), Ref.m(a, y)))), Instrs.m(a, rest)), Ws.m(a, ks)),
          Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(3n, a), Nat.add(W32.m(a, d), z)), Ws.m(a, tail),
            Nat.add(Instrs.m(a, rest), Nat.add(Nat.add(Ref.m(a, x), Ref.m(a, y)), Ws.m(a, ks))), etail),
          Li.lineq([a, W32.m(a, d), Ref.m(a, x), Ref.m(a, y), Instrs.m(a, rest), Ws.m(a, ks)],
            Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.v{5n}}}}},
            Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.v{4n}}, Li.Ex.v{5n}}, {==})))

def out.body.m(+a: Nat, o: Cd.Out, +f: Nt.Fn, +k: Nat) -> {Body.m(a, Cd.Out.body(o, f, k)) == Nat.add(a, Out.m(a, o)) : Nat}:
  match o:
    case Cd.Out{+n, _, +xs}:
      Equal.cong(Nat, Nat, z => Nat.add(a, z), Ws.m(a, Cd.Instrs.words(xs, U32.shln(n, 2n), Nil{})), Instrs.m(a, xs),
        Equal.trans(Nat, Ws.m(a, Cd.Instrs.words(xs, U32.shln(n, 2n), Nil{})), Nat.add(Instrs.m(a, xs), 0n), Instrs.m(a, xs),
          instrs.words.m(a, xs, U32.shln(n, 2n), Nil{}), K.add.zero(Instrs.m(a, xs))))

def out.body.len(+o: Cd.Out, +g: Nt.Fn, +k: Nat) -> {Body.len(Cd.Out.body(o, g, k)) == 1n+Out.w(o) : Nat}:
  Equal.trans(Nat, Body.len(Cd.Out.body(o, g, k)), Body.m(1n, Cd.Out.body(o, g, k)), 1n+Out.w(o),
    Equal.sym(Nat, Body.m(1n, Cd.Out.body(o, g, k)), Body.len(Cd.Out.body(o, g, k)), body.m.one(Cd.Out.body(o, g, k))),
    out.body.m(1n, o, g, k))

def out.ins.m(+a: Nat, o: Cd.Out, +i: Cd.Instr) -> {Out.m(a, Cd.Out.ins(o, i)) == Nat.add(Instr.m(a, i), Out.m(a, o)) : Nat}:
  match o:
    case Cd.Out{_, _, _}:
      {==}

def out.uses.m(+a: Nat, o: Cd.Out, +d: Nat) -> {Out.m(a, Cd.Out.uses(o, d)) == Out.m(a, o) : Nat}:
  match o:
    case Cd.Out{_, _, _}:
      {==}

def put.m(+a: Nat, +o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out) ->
  {Out.m(a, Cd.Put(o, x, y, d, r)) == Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, x), Ref.m(a, y))), Out.m(a, r)) : Nat}:
  Equal.trans(Nat, Out.m(a, Cd.Put(o, x, y, d, r)),
    Nat.add(Nat.add(Nat.mul(3n, a), Nat.add(a, Nat.add(Ref.m(a, x), Ref.m(a, y)))), Out.m(a, r)),
    Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, x), Ref.m(a, y))), Out.m(a, r)),
    out.ins.m(a, r, Cd.Instr{o, x, y, 0, Cd.Word32.k{U32.from_nat(d)}}),
    Li.lineq([a, Ref.m(a, x), Ref.m(a, y), Out.m(a, r)],
      Li.Ex.add{Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}},
      Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}, {==}))

def give.m(+a: Nat, +o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out) ->
  {Out.m(a, Cd.Give(o, x, y, d, r)) == Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, x), Ref.m(a, y))), Out.m(a, r)) : Nat}:
  Equal.trans(Nat, Out.m(a, Cd.Give(o, x, y, d, r)), Out.m(a, Cd.Put(o, x, y, d, r)),
    Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, x), Ref.m(a, y))), Out.m(a, r)),
    out.uses.m(a, Cd.Put(o, x, y, d, r), d), put.m(a, o, x, y, d, r))

def test.m(+a: Nat, +o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +k: U32, +r: Cd.Out) ->
  {Out.m(a, Cd.Test(o, x, y, k, r)) == Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, x), Ref.m(a, y))), Out.m(a, r)) : Nat}:
  Equal.trans(Nat, Out.m(a, Cd.Test(o, x, y, k, r)),
    Nat.add(Nat.add(Nat.mul(3n, a), Nat.add(a, Nat.add(Ref.m(a, x), Ref.m(a, y)))), Out.m(a, r)),
    Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, x), Ref.m(a, y))), Out.m(a, r)),
    out.ins.m(a, r, Cd.Instr{o, x, y, 0, Cd.Far(k, r)}),
    Li.lineq([a, Ref.m(a, x), Ref.m(a, y), Out.m(a, r)],
      Li.Ex.add{Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}},
      Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}, {==}))

def go.m(+a: Nat, +k: U32, +r: Cd.Out) -> {Out.m(a, Cd.Go(k, r)) == Nat.add(Nat.mul(4n, a), Out.m(a, r)) : Nat}:
  Equal.trans(Nat, Out.m(a, Cd.Go(k, r)),
    Nat.add(Nat.add(Nat.mul(3n, a), Nat.add(a, 0n)), Out.m(a, r)), Nat.add(Nat.mul(4n, a), Out.m(a, r)),
    out.ins.m(a, r, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(k, r)}),
    Li.lineq([a, Out.m(a, r)],
      Li.Ex.add{Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.v{1n}},
      Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==}))

def last.m(+a: Nat, +o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +i: Nat, +d: Cd.Word32, +r: Cd.Out) ->
  {Out.m(a, Cd.Last(o, x, y, i, d, r)) == Nat.add(Nat.add(Nat.mul(3n, a), Nat.add(W32.m(a, d), Nat.add(Ref.m(a, x), Ref.m(a, y)))), Out.m(a, r)) : Nat}:
  out.ins.m(a, r, Cd.Instr{o, x, y, U32.from_nat(i), d})

def host.put.m(+a: Nat, +s: U32, +x: Cd.Ref, +y: Cd.Ref, +r: Cd.Out) ->
  {Out.m(a, Cd.Host.put(s, x, y, r)) == Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, x), Ref.m(a, y))), Out.m(a, r)) : Nat}:
  Equal.trans(Nat, Out.m(a, Cd.Host.put(s, x, y, r)),
    Nat.add(Nat.add(Nat.mul(3n, a), Nat.add(a, Nat.add(Ref.m(a, x), Ref.m(a, y)))), Out.m(a, r)),
    Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, x), Ref.m(a, y))), Out.m(a, r)),
    out.ins.m(a, r, Cd.Instr{Ma.Op.host{}, x, y, 0, Cd.Word32.k{s}}),
    Li.lineq([a, Ref.m(a, x), Ref.m(a, y), Out.m(a, r)],
      Li.Ex.add{Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}},
      Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}, {==}))

def reg.put.m(+a: Nat, +i: U32, +x: Cd.Ref, +r: Cd.Out) ->
  {Out.m(a, Cd.Reg.put(i, x, r)) == Nat.add(Nat.add(Nat.mul(4n, a), Ref.m(a, x)), Out.m(a, r)) : Nat}:
  Equal.trans(Nat, Out.m(a, Cd.Reg.put(i, x, r)),
    Nat.add(Nat.add(Nat.mul(3n, a), Nat.add(a, Nat.add(Ref.m(a, x), 0n))), Out.m(a, r)),
    Nat.add(Nat.add(Nat.mul(4n, a), Ref.m(a, x)), Out.m(a, r)),
    out.ins.m(a, r, Cd.Instr{Ma.Op.set{}, x, Cd.Ref.any{}, 0, Cd.Word32.k{i}}),
    Li.lineq([a, Ref.m(a, x), Out.m(a, r)],
      Li.Ex.add{Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}}, Li.Ex.v{2n}},
      Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, {==}))

def steps.join.m(+a: Nat, xs: List<&2, Cd.Step>, +ys: List<&2, Cd.Step>) ->
  {Steps.m(a, Cd.Steps.join(xs, ys)) == Nat.add(Steps.m(a, xs), Steps.m(a, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      Equal.trans(Nat,
        Nat.add(Step.m(a, s), Steps.m(a, Cd.Steps.join(rest, ys))),
        Nat.add(Step.m(a, s), Nat.add(Steps.m(a, rest), Steps.m(a, ys))),
        Nat.add(Nat.add(Step.m(a, s), Steps.m(a, rest)), Steps.m(a, ys)),
        Equal.cong(Nat, Nat, z => Nat.add(Step.m(a, s), z), Steps.m(a, Cd.Steps.join(rest, ys)), Nat.add(Steps.m(a, rest), Steps.m(a, ys)), steps.join.m(a, rest, ys)),
        Equal.sym(Nat, Nat.add(Nat.add(Step.m(a, s), Steps.m(a, rest)), Steps.m(a, ys)), Nat.add(Step.m(a, s), Nat.add(Steps.m(a, rest), Steps.m(a, ys))), K.add.assoc(Step.m(a, s), Steps.m(a, rest), Steps.m(a, ys))))

def steps.put.m(+a: Nat, ss: List<&2, Cd.Step>, +h: U32, +k: U32, +r: Cd.Out) ->
  {Out.m(a, Cd.Steps.put(ss, h, k, r)) == Nat.add(Steps.m(a, ss), Out.m(a, r)) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{Cd.Step.need{+o, +x, +y}, +rest}:
      +p = Cd.Steps.put(rest, h, k, r)
      +w = Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, x), Ref.m(a, y)))
      Equal.trans(Nat, Out.m(a, Cd.Test(o, x, y, k, p)), Nat.add(w, Out.m(a, p)), Nat.add(Nat.add(w, Steps.m(a, rest)), Out.m(a, r)),
        test.m(a, o, x, y, k, p),
        Equal.trans(Nat, Nat.add(w, Out.m(a, p)), Nat.add(w, Nat.add(Steps.m(a, rest), Out.m(a, r))), Nat.add(Nat.add(w, Steps.m(a, rest)), Out.m(a, r)),
          Equal.cong(Nat, Nat, z => Nat.add(w, z), Out.m(a, p), Nat.add(Steps.m(a, rest), Out.m(a, r)), steps.put.m(a, rest, h, k, r)),
          Equal.sym(Nat, Nat.add(Nat.add(w, Steps.m(a, rest)), Out.m(a, r)), Nat.add(w, Nat.add(Steps.m(a, rest), Out.m(a, r))), K.add.assoc(w, Steps.m(a, rest), Out.m(a, r)))))
    case Con{Cd.Step.hit{+o, +x, +y}, +rest}:
      +p = Cd.Steps.put(rest, h, k, r)
      +w = Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, x), Ref.m(a, y)))
      Equal.trans(Nat, Out.m(a, Cd.Test(Ma.Op.no{o}, x, y, h, p)), Nat.add(w, Out.m(a, p)), Nat.add(Nat.add(w, Steps.m(a, rest)), Out.m(a, r)),
        test.m(a, Ma.Op.no{o}, x, y, h, p),
        Equal.trans(Nat, Nat.add(w, Out.m(a, p)), Nat.add(w, Nat.add(Steps.m(a, rest), Out.m(a, r))), Nat.add(Nat.add(w, Steps.m(a, rest)), Out.m(a, r)),
          Equal.cong(Nat, Nat, z => Nat.add(w, z), Out.m(a, p), Nat.add(Steps.m(a, rest), Out.m(a, r)), steps.put.m(a, rest, h, k, r)),
          Equal.sym(Nat, Nat.add(Nat.add(w, Steps.m(a, rest)), Out.m(a, r)), Nat.add(w, Nat.add(Steps.m(a, rest), Out.m(a, r))), K.add.assoc(w, Steps.m(a, rest), Out.m(a, r)))))

def calc.put.m(+a: Nat, c: Cd.Calc, +d: Nat, +r: Cd.Out) ->
  {Out.m(a, Cd.Calc.put(c, d, r)) == Nat.add(Calc.m(a, c), Out.m(a, r)) : Nat}:
  match c:
    case Cd.Calc{+o, +x, +y}:
      give.m(a, o, x, y, d, r)
    case Cd.Calc.two{+o, +x, +y, +p, +z}:
      +o1 = Cd.Give(p, Cd.Ref.local{d}, z, d, r)
      Equal.trans(Nat,
        Out.m(a, Cd.Give(o, x, y, d, o1)),
        Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, x), Ref.m(a, y))), Out.m(a, o1)),
        Nat.add(Nat.add(Nat.mul(8n, a), Nat.add(Ref.m(a, x), Nat.add(Ref.m(a, y), Ref.m(a, z)))), Out.m(a, r)),
        give.m(a, o, x, y, d, o1),
        Equal.trans(Nat,
          Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, x), Ref.m(a, y))), Out.m(a, o1)),
          Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, x), Ref.m(a, y))), Nat.add(Nat.add(Nat.mul(4n, a), Ref.m(a, z)), Out.m(a, r))),
          Nat.add(Nat.add(Nat.mul(8n, a), Nat.add(Ref.m(a, x), Nat.add(Ref.m(a, y), Ref.m(a, z)))), Out.m(a, r)),
          Equal.cong(Nat, Nat, w => Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, x), Ref.m(a, y))), w),
            Out.m(a, o1), Nat.add(Nat.add(Nat.mul(4n, a), Ref.m(a, z)), Out.m(a, r)), give.m(a, p, Cd.Ref.local{d}, z, d, r)),
          Li.lineq([a, Ref.m(a, x), Ref.m(a, y), Ref.m(a, z), Out.m(a, r)],
            Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{3n}}, Li.Ex.v{4n}}},
            Li.Ex.add{Li.Ex.add{Li.Ex.mul{8n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.v{4n}}, {==})))

def grow.put.m(+a: Nat, +b: U32, +x: Cd.Ref, +d: Nat, +t: Nat, +r: Cd.Out) ->
  {Out.m(a, Cd.Grow.put(b, x, d, t, r)) == Nat.add(Nat.add(Nat.mul(56n, a), Nat.add(Ref.m(a, x), Ref.m(a, x))), Out.m(a, r)) : Nat}:
  +p = U32.add(14, U32.shln(b, 1n))
  +q = U32.inc(p)
  +l = Cd.Local(t)
  +no = Cd.Give(Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, d, r)
  +yes = Cd.Give(Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, Cd.Reg.put(p, l, Cd.Go(Cd.Out.count(r), no)))
  +n = Cd.Out.count(no)
  +ask = Cd.Host.put(Cd.Status.pages(), Cd.Const(b, 0), Cd.Ref.local{1n+t}, Cd.Reg.put(q, Cd.Ref.reg{2}, Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n, yes)))
  +s1 = Cd.Give(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask)
  +s2 = Cd.Test(Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), s1)
  +s3 = Cd.Test(Ma.Op.lt{}, l, Cd.Const(65536, 0), n, s2)
  +s4 = Cd.Give(Ma.Op.add{}, Cd.Ref.reg{p}, x, t, s3)
  +eno : {Out.m(a, no) == Nat.add(Nat.mul(6n, a), Out.m(a, r)) : Nat} =
    Equal.trans(Nat, Out.m(a, no), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Nat.add(a, a), 0n)), Out.m(a, r)), Nat.add(Nat.mul(6n, a), Out.m(a, r)),
      give.m(a, Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, d, r),
      Li.lineq([a, Out.m(a, r)], Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.k{0n}}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==}))
  +eyes : {Out.m(a, yes) == Nat.add(Nat.mul(18n, a), Out.m(a, r)) : Nat} =
    %Equal.sym(Nat, Out.m(a, yes), Nat.add(Nat.add(Nat.mul(4n, a), 0n), Out.m(a, Cd.Reg.put(p, l, Cd.Go(Cd.Out.count(r), no)))),
      give.m(a, Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, Cd.Reg.put(p, l, Cd.Go(Cd.Out.count(r), no)))) : {_ == Nat.add(Nat.mul(18n, a), Out.m(a, r)) : Nat}
    %Equal.sym(Nat, Out.m(a, Cd.Reg.put(p, l, Cd.Go(Cd.Out.count(r), no))), Nat.add(Nat.add(Nat.mul(4n, a), 0n), Out.m(a, Cd.Go(Cd.Out.count(r), no))),
      reg.put.m(a, p, l, Cd.Go(Cd.Out.count(r), no))) : {Nat.add(Nat.add(Nat.mul(4n, a), 0n), _) == Nat.add(Nat.mul(18n, a), Out.m(a, r)) : Nat}
    %Equal.sym(Nat, Out.m(a, Cd.Go(Cd.Out.count(r), no)), Nat.add(Nat.mul(4n, a), Out.m(a, no)),
      go.m(a, Cd.Out.count(r), no)) : {Nat.add(Nat.add(Nat.mul(4n, a), 0n), Nat.add(Nat.add(Nat.mul(4n, a), 0n), _)) == Nat.add(Nat.mul(18n, a), Out.m(a, r)) : Nat}
    %Equal.sym(Nat, Out.m(a, no), Nat.add(Nat.mul(6n, a), Out.m(a, r)),
      eno) : {Nat.add(Nat.add(Nat.mul(4n, a), 0n), Nat.add(Nat.add(Nat.mul(4n, a), 0n), Nat.add(Nat.mul(4n, a), _))) == Nat.add(Nat.mul(18n, a), Out.m(a, r)) : Nat}
    Li.lineq([a, Out.m(a, r)],
      Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}}},
      Li.Ex.add{Li.Ex.mul{18n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==})
  +eask : {Out.m(a, ask) == Nat.add(Nat.mul(32n, a), Out.m(a, r)) : Nat} =
    %Equal.sym(Nat, Out.m(a, ask), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Nat.add(a, a), 0n)), Out.m(a, Cd.Reg.put(q, Cd.Ref.reg{2}, Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n, yes)))),
      host.put.m(a, Cd.Status.pages(), Cd.Const(b, 0), Cd.Ref.local{1n+t}, Cd.Reg.put(q, Cd.Ref.reg{2}, Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n, yes)))) : {_ == Nat.add(Nat.mul(32n, a), Out.m(a, r)) : Nat}
    %Equal.sym(Nat, Out.m(a, Cd.Reg.put(q, Cd.Ref.reg{2}, Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n, yes))), Nat.add(Nat.add(Nat.mul(4n, a), 0n), Out.m(a, Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n, yes))),
      reg.put.m(a, q, Cd.Ref.reg{2}, Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n, yes))) : {Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Nat.add(a, a), 0n)), _) == Nat.add(Nat.mul(32n, a), Out.m(a, r)) : Nat}
    %Equal.sym(Nat, Out.m(a, Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n, yes)), Nat.add(Nat.add(Nat.mul(4n, a), 0n), Out.m(a, yes)),
      test.m(a, Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n, yes)) : {Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Nat.add(a, a), 0n)), Nat.add(Nat.add(Nat.mul(4n, a), 0n), _)) == Nat.add(Nat.mul(32n, a), Out.m(a, r)) : Nat}
    %Equal.sym(Nat, Out.m(a, yes), Nat.add(Nat.mul(18n, a), Out.m(a, r)),
      eyes) : {Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Nat.add(a, a), 0n)), Nat.add(Nat.add(Nat.mul(4n, a), 0n), Nat.add(Nat.add(Nat.mul(4n, a), 0n), _))) == Nat.add(Nat.mul(32n, a), Out.m(a, r)) : Nat}
    Li.lineq([a, Out.m(a, r)],
      Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.mul{18n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}}},
      Li.Ex.add{Li.Ex.mul{32n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==})
  +es3 : {Out.m(a, s3) == Nat.add(Nat.mul(46n, a), Out.m(a, r)) : Nat} =
    %Equal.sym(Nat, Out.m(a, s3), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(a, a)), Out.m(a, s2)),
      test.m(a, Ma.Op.lt{}, l, Cd.Const(65536, 0), n, s2)) : {_ == Nat.add(Nat.mul(46n, a), Out.m(a, r)) : Nat}
    %Equal.sym(Nat, Out.m(a, s2), Nat.add(Nat.add(Nat.mul(4n, a), 0n), Out.m(a, s1)),
      test.m(a, Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), s1)) : {Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(a, a)), _) == Nat.add(Nat.mul(46n, a), Out.m(a, r)) : Nat}
    %Equal.sym(Nat, Out.m(a, s1), Nat.add(Nat.add(Nat.mul(4n, a), 0n), Out.m(a, ask)),
      give.m(a, Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask)) : {Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(a, a)), Nat.add(Nat.add(Nat.mul(4n, a), 0n), _)) == Nat.add(Nat.mul(46n, a), Out.m(a, r)) : Nat}
    %Equal.sym(Nat, Out.m(a, ask), Nat.add(Nat.mul(32n, a), Out.m(a, r)),
      eask) : {Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(a, a)), Nat.add(Nat.add(Nat.mul(4n, a), 0n), Nat.add(Nat.add(Nat.mul(4n, a), 0n), _))) == Nat.add(Nat.mul(46n, a), Out.m(a, r)) : Nat}
    Li.lineq([a, Out.m(a, r)],
      Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.mul{32n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}}},
      Li.Ex.add{Li.Ex.mul{46n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==})
  %Equal.sym(Nat, Out.m(a, Cd.Test(Ma.Op.lt{}, x, Cd.Const(65536, 0), n, s4)), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, x), Nat.add(a, a))), Out.m(a, s4)),
    test.m(a, Ma.Op.lt{}, x, Cd.Const(65536, 0), n, s4)) : {_ == Nat.add(Nat.add(Nat.mul(56n, a), Nat.add(Ref.m(a, x), Ref.m(a, x))), Out.m(a, r)) : Nat}
  %Equal.sym(Nat, Out.m(a, s4), Nat.add(Nat.add(Nat.mul(4n, a), Ref.m(a, x)), Out.m(a, s3)),
    give.m(a, Ma.Op.add{}, Cd.Ref.reg{p}, x, t, s3)) : {Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, x), Nat.add(a, a))), _) == Nat.add(Nat.add(Nat.mul(56n, a), Nat.add(Ref.m(a, x), Ref.m(a, x))), Out.m(a, r)) : Nat}
  %Equal.sym(Nat, Out.m(a, s3), Nat.add(Nat.mul(46n, a), Out.m(a, r)),
    es3) : {Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, x), Nat.add(a, a))), Nat.add(Nat.add(Nat.mul(4n, a), Ref.m(a, x)), _)) == Nat.add(Nat.add(Nat.mul(56n, a), Nat.add(Ref.m(a, x), Ref.m(a, x))), Out.m(a, r)) : Nat}
  Li.lineq([a, Ref.m(a, x), Out.m(a, r)],
    Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{46n, Li.Ex.v{0n}}, Li.Ex.v{2n}}}},
    Li.Ex.add{Li.Ex.add{Li.Ex.mul{56n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, {==})

# Bool.pick & small inequality helpers
# ------------------------------------

def pick.le(-A: Data, b: Bool, f: A -> Nat, +x: A, +y: A, +bound: Nat,
  hx: Li.Le(f(x), bound), hy: Li.Le(f(y), bound)) -> Li.Le(f(Bool.pick(A, b, x, y)), bound):
  match b:
    case True{}:
      hx
    case False{}:
      hy

def le.step.xy(+a: Nat, +x: Nat, +y: Nat) ->
  Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(x, y)), 0n), Nat.add(Nat.mul(6n, a), Nat.add(Nat.add(x, x), y))):
  Li.lin([a, x, y], Nil{},
    Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.k{0n}},
    Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, {==}, {==})

def le.step.xc(+a: Nat, +x: Nat, +y: Nat) ->
  Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(x, Nat.add(a, a))), 0n), Nat.add(Nat.mul(6n, a), Nat.add(Nat.add(x, x), y))):
  Li.lin([a, x, y], Nil{},
    Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}}, Li.Ex.k{0n}},
    Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, {==}, {==})

def le.step.bits(+a: Nat, +x: Nat, +y: Nat) ->
  Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(x, Nat.add(a, a))), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(y, Nat.add(a, a))), 0n)),
    Nat.add(Nat.mul(12n, a), Nat.add(Nat.add(x, x), y))):
  Li.lin([a, x, y], Nil{},
    Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}}, Li.Ex.k{0n}}},
    Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, {==}, {==})

def le.step.lab(+a: Nat, +x: Nat, +y: Nat) ->
  Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(x, 1n+a)), 0n), Nat.add(Nat.mul(6n, a), Nat.add(1n, Nat.add(Nat.add(x, x), y)))):
  Li.lin([a, x, y], Nil{},
    Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}}, Li.Ex.k{0n}},
    Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}}, {==}, {==})

def le.calc.xy(+a: Nat, +x: Nat, +y: Nat) ->
  Li.Le(Nat.add(Nat.mul(4n, a), Nat.add(x, y)), Nat.add(Nat.mul(6n, a), Nat.add(Nat.add(x, x), y))):
  Li.lin([a, x, y], Nil{},
    Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}},
    Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, {==}, {==})

def le.calc.xx(+a: Nat, +x: Nat, +y: Nat) ->
  Li.Le(Nat.add(Nat.mul(4n, a), Nat.add(x, x)), Nat.add(Nat.mul(6n, a), Nat.add(Nat.add(x, x), y))):
  Li.lin([a, x, y], Nil{},
    Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}},
    Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, {==}, {==})

def le.calc.x0(+a: Nat, +x: Nat, +y: Nat) ->
  Li.Le(Nat.add(Nat.mul(4n, a), Nat.add(x, 0n)), Nat.add(Nat.mul(6n, a), Nat.add(Nat.add(x, x), y))):
  Li.lin([a, x, y], Nil{},
    Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}},
    Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, {==}, {==})

def le.calc.xc(+a: Nat, +x: Nat, +y: Nat) ->
  Li.Le(Nat.add(Nat.mul(4n, a), Nat.add(x, Nat.add(a, a))), Nat.add(Nat.mul(6n, a), Nat.add(Nat.add(x, x), y))):
  Li.lin([a, x, y], Nil{},
    Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}},
    Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, {==}, {==})

def le.calc.xcc(+a: Nat, +x: Nat, +y: Nat) ->
  Li.Le(Nat.add(Nat.mul(8n, a), Nat.add(x, Nat.add(Nat.add(a, a), Nat.add(a, a)))), Nat.add(Nat.mul(12n, a), Nat.add(Nat.add(x, x), y))):
  Li.lin([a, x, y], Nil{},
    Li.Ex.add{Li.Ex.mul{8n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}}},
    Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, {==}, {==})

# Structural single-pass upper bound on Nt.Exp / Nt.Ins / Nt.Fun
# --------------------------------------------------------------

def Test.labs(o: Nt.Test) -> Nat:
  match o:
    case Nt.Test.ctor{_}:
      1n
    case Nt.Test.exact{_, _}:
      1n
    case Nt.Test.lab{_}:
      1n
    case _:
      0n

def Test.c(o: Nt.Test) -> Nat:
  match o:
    case Nt.Test.ctor{_}:
      12n
    case Nt.Test.count{_, _}:
      12n
    case Nt.Test.exact{_, _}:
      12n
    case Nt.Test.bits{}:
      12n
    case _:
      6n

def Prim.c(p: Nt.Prim) -> Nat:
  match p:
    case Nt.Prim.u32_fit{_}:
      12n
    case _:
      6n

def Op.c(o: Nt.Op) -> Nat:
  match o:
    case Nt.Op.prim{p}:
      Prim.c(p)
    case _:
      6n

def Cell.m(a: Nat, t: Nt.Cell) -> Nat:
  match t:
    case Nt.Cell.ctor{_, _}:
      1n
    case _:
      a

def Wd.m(+a: Nat, w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.ptr{t, _, _, _}:
      Nat.add(a, Cell.m(a, t))
    case Nt.Wd.ctor{_}:
      Nat.add(a, 1n)
    case Nt.Wd.odd{_}:
      Nat.add(a, 1n)
    case Nt.Wd.lab{_}:
      1n+a
    case _:
      Nat.add(a, a)

def Exp.ref.m(+a: Nat, e: Nt.Exp) -> Nat:
  match e:
    case Nt.Exp.imm{w}:
      Wd.m(a, w)
    case _:
      0n

def Exp.m.go(e: Nt.Exp, need: Bool, +a: Nat) -> Nat:
  match e:
    case Nt.Exp.loc{_}:
      Bool.pick(Nat, need, 0n, Nat.mul(4n, a))
    case Nt.Exp.imm{w}:
      Bool.pick(Nat, need, 0n, Nat.add(Nat.mul(4n, a), Wd.m(a, w)))
    case Nt.Exp.reg{_}:
      Bool.pick(Nat, need, 0n, Nat.mul(4n, a))
    case Nt.Exp.load{+x, _}:
      Nat.add(Nat.mul(6n, a), Nat.add(Exp.m.go(x, True{}, a), Exp.ref.m(a, x)))
    case Nt.Exp.field{_, +x, _}:
      Nat.add(Nat.mul(22n, a), Nat.add(Exp.m.go(x, True{}, a), Nat.mul(3n, Exp.ref.m(a, x))))
    case Nt.Exp.byte{+x, +y}:
      Nat.add(Nat.mul(4n, a), Nat.add(Exp.m.go(x, True{}, a), Nat.add(Exp.m.go(y, True{}, a), Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, y)))))
    case Nt.Exp.op{o, +x, +y}:
      Nat.add(Nat.mul(Op.c(o), a), Nat.add(Exp.m.go(x, True{}, a), Nat.add(Exp.m.go(y, True{}, a), Nat.add(Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, x)), Exp.ref.m(a, y)))))
    case Nt.Exp.if{+o, +x, +y, a0, b0}:
      Nat.add(Nat.mul(4n, a), Nat.add(Nat.mul(Test.c(o), a), Nat.add(Test.labs(o),
        Nat.add(Nat.add(Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, x)), Exp.ref.m(a, y)),
          Nat.add(Exp.m.go(x, True{}, a), Nat.add(Exp.m.go(y, True{}, a), Nat.add(Exp.m.go(a0, False{}, a), Exp.m.go(b0, False{}, a))))))))

def Exp.m(+a: Nat, e: Nt.Exp) -> Nat:
  Exp.m.go(e, False{}, a)

def Exp.need.m(+a: Nat, e: Nt.Exp) -> Nat:
  Exp.m.go(e, True{}, a)

def Exp.arg.m(+a: Nat, +e: Nt.Exp) -> Nat:
  Nat.add(Nat.mul(2n, a), Nat.add(Exp.need.m(a, e), Exp.ref.m(a, e)))

def Exps.m(+a: Nat, es: List<&2, Nt.Exp>) -> Nat:
  match es:
    case Nil{}:
      0n
    case Con{e, rest}:
      Nat.add(Exp.arg.m(a, e), Exps.m(a, rest))

def Exps.only.m(+a: Nat, es: List<&2, Nt.Exp>) -> Nat:
  match es:
    case Nil{}:
      0n
    case Con{e, rest}:
      Nat.add(Exp.need.m(a, e), Exps.only.m(a, rest))

def Exps.refs.m(+a: Nat, es: List<&2, Nt.Exp>) -> Nat:
  match es:
    case Nil{}:
      0n
    case Con{e, rest}:
      Nat.add(Nat.add(Nat.mul(2n, a), Exp.ref.m(a, e)), Exps.refs.m(a, rest))

def Ins.m(+a: Nat, c: Nt.Ins) -> Nat:
  match c:
    case Nt.Ins.let{e, d}:
      Nat.add(Exp.m(a, e), Ins.m(a, d))
    case Nt.Ins.if{+o, +x, +y, a0, b0}:
      Nat.add(Nat.mul(Test.c(o), a), Nat.add(Test.labs(o),
        Nat.add(Nat.add(Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, x)), Exp.ref.m(a, y)),
          Nat.add(Exp.need.m(a, x), Nat.add(Exp.need.m(a, y), Nat.add(Ins.m(a, a0), Ins.m(a, b0)))))))
    case Nt.Ins.cell{t, es, d}:
      Nat.add(Nat.mul(11n, a), Nat.add(Cell.m(a, t), Nat.add(Exps.m(a, es), Ins.m(a, d))))
    case Nt.Ins.call{_, es, d}:
      Nat.add(Nat.mul(6n, a), Nat.add(Exps.m(a, es), Ins.m(a, d)))
    case Nt.Ins.fix{+o, +x, +y, a0, _, es, d}:
      Nat.add(Nat.mul(22n, a), Nat.add(Nat.mul(Test.c(o), a), Nat.add(Test.labs(o),
        Nat.add(Nat.add(Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, x)), Exp.ref.m(a, y)),
          Nat.add(Exp.need.m(a, x), Nat.add(Exp.need.m(a, y), Nat.add(Exp.m(a, a0), Nat.add(Exps.m(a, es), Ins.m(a, d)))))))))
    case Nt.Ins.store{x, _, e, d}:
      Nat.add(Exp.arg.m(a, x), Nat.add(Exp.arg.m(a, e), Ins.m(a, d)))
    case Nt.Ins.set{_, e, d}:
      Nat.add(Nat.mul(2n, a), Nat.add(Exp.arg.m(a, e), Ins.m(a, d)))
    case Nt.Ins.put{x, y, e, d}:
      Nat.add(Nat.mul(2n, a), Nat.add(Exp.arg.m(a, x), Nat.add(Exp.arg.m(a, y), Nat.add(Exp.arg.m(a, e), Ins.m(a, d)))))
    case Nt.Ins.grow{+e, d}:
      Nat.add(Nat.mul(56n, a), Nat.add(Exp.need.m(a, e), Nat.add(Nat.add(Exp.ref.m(a, e), Exp.ref.m(a, e)), Ins.m(a, d))))
    case Nt.Ins.flat_get{e, d}:
      Nat.add(Nat.mul(2n, a), Nat.add(Exp.arg.m(a, e), Ins.m(a, d)))
    case Nt.Ins.flat_set{x, e, d}:
      Nat.add(Exp.arg.m(a, x), Nat.add(Exp.arg.m(a, e), Ins.m(a, d)))
    case Nt.Ins.flat_grow{+e, d}:
      Nat.add(Nat.mul(56n, a), Nat.add(Exp.need.m(a, e), Nat.add(Nat.add(Exp.ref.m(a, e), Exp.ref.m(a, e)), Ins.m(a, d))))
    case Nt.Ins.jump{_, es}:
      Nat.add(Nat.mul(4n, a), Exps.m(a, es))
    case Nt.Ins.goto{e, es}:
      Nat.add(Nat.mul(4n, a), Nat.add(Exp.arg.m(a, e), Exps.m(a, es)))
    case Nt.Ins.ret{e}:
      Nat.add(Nat.mul(2n, a), Exp.arg.m(a, e))
    case Nt.Ins.trap{}:
      Nat.mul(4n, a)

def Fun.m(+a: Nat, f: Nt.Fun) -> Nat:
  match f:
    case Nt.Fun{_, _, c}:
      Nat.add(a, Ins.m(a, c))

def Funs.m(+a: Nat, fs: List<&2, Nt.Fun>) -> Nat:
  match fs:
    case Nil{}:
      0n
    case Con{f, rest}:
      Nat.add(Fun.m(a, f), Funs.m(a, rest))

def Fun.w(f: Nt.Fun) -> Nat:
  Fun.m(1n, f)

def Funs.w(fs: List<&2, Nt.Fun>) -> Nat:
  Funs.m(1n, fs)

# Structural proofs: Wd, Ref, Test, Calc, Field
# ---------------------------------------------

def ptr.high.m(+a: Nat, t: Nt.Cell, +d: Bool, +u: Bool) -> {W32.m(a, Cd.Ptr.high(t, d, u)) == Cell.m(a, t) : Nat}:
  match t:
    case Nt.Cell.ctor{_, _}:
      {==}
    case Nt.Cell.pair{_}:
      {==}
    case Nt.Cell.fun{}:
      {==}
    case Nt.Cell.exp{}:
      {==}
    case Nt.Cell.con{}:
      {==}
    case Nt.Cell.frame{}:
      {==}

def wd.ref.m(+a: Nat, w: Nt.Wd) -> {Ref.m(a, Cd.Wd.ref(w)) == Wd.m(a, w) : Nat}:
  match w:
    case Nt.Wd.ptr{+t, +d, _, +u}:
      Equal.cong(Nat, Nat, z => Nat.add(a, z), W32.m(a, Cd.Ptr.high(t, d, u)), Cell.m(a, t), ptr.high.m(a, t, d, u))
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}

def load.ref.m(+a: Nat, ok: Bool, e: Nt.Exp, +i: Nat, +t: Nat) ->
  {Ref.m(a, Maybe.default(&2, Cd.Ref, Cd.Load.ref(ok, e, i), Cd.Ref.local{t})) == 0n : Nat}:
  match ok e:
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

def exp.ref.m(+a: Nat, e: Nt.Exp, +ok: Bool, +t: Nat) -> {Ref.m(a, Cd.Exp.ref(e, ok, t)) == Exp.ref.m(a, e) : Nat}:
  match e:
    case Nt.Exp.loc{_}:
      {==}
    case Nt.Exp.imm{+w}:
      wd.ref.m(a, w)
    case Nt.Exp.reg{_}:
      {==}
    case Nt.Exp.load{+x, +i}:
      load.ref.m(a, ok && Nat.is_lt(i, 1000n), x, i, t)
    case Nt.Exp.field{_, _, _}:
      {==}
    case Nt.Exp.byte{_, _}:
      {==}
    case Nt.Exp.op{_, _, _}:
      {==}
    case Nt.Exp.if{_, _, _, _, _}:
      {==}

def exp.ref.le(+a: Nat, e: Nt.Exp) -> Li.Le(Exp.ref.m(a, e), Exp.m(a, e)):
  match e:
    case Nt.Exp.imm{+w}:
      Li.lin([a, Wd.m(a, w)], Nil{}, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==}, {==})
    case Nt.Exp.loc{_}:
      K.le.of_zero(Nat.mul(4n, a))
    case Nt.Exp.reg{_}:
      K.le.of_zero(Nat.mul(4n, a))
    case Nt.Exp.load{+x, _}:
      K.le.of_zero(Nat.add(Nat.mul(6n, a), Nat.add(Exp.need.m(a, x), Exp.ref.m(a, x))))
    case Nt.Exp.field{_, +x, _}:
      K.le.of_zero(Nat.add(Nat.mul(22n, a), Nat.add(Exp.need.m(a, x), Nat.mul(3n, Exp.ref.m(a, x)))))
    case Nt.Exp.byte{+x, +y}:
      K.le.of_zero(Nat.add(Nat.mul(4n, a), Nat.add(Exp.need.m(a, x), Nat.add(Exp.need.m(a, y), Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, y))))))
    case Nt.Exp.op{+o, +x, +y}:
      K.le.of_zero(Nat.add(Nat.mul(Op.c(o), a), Nat.add(Exp.need.m(a, x), Nat.add(Exp.need.m(a, y), Nat.add(Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, x)), Exp.ref.m(a, y))))))
    case Nt.Exp.if{+o, +x, +y, +a0, +b0}:
      K.le.of_zero(Nat.add(Nat.mul(4n, a), Nat.add(Nat.mul(Test.c(o), a), Nat.add(Test.labs(o),
        Nat.add(Nat.add(Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, x)), Exp.ref.m(a, y)),
          Nat.add(Exp.need.m(a, x), Nat.add(Exp.need.m(a, y), Nat.add(Exp.m(a, a0), Exp.m(a, b0)))))))))

def le.one.xc(+a: Nat, +x: Nat) ->
  Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(x, Nat.add(a, a))), 0n), Nat.add(Nat.mul(6n, a), x)):
  Li.lin([a, x], Nil{},
    Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}}, Li.Ex.k{0n}},
    Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==}, {==})

def special.is.m(+a: Nat, s: Nt.Special, +x: Cd.Ref) ->
  Li.Le(Steps.m(a, Cd.Special.is(s, x)), Nat.add(Nat.mul(6n, a), Ref.m(a, x))):
  match s:
    case Nt.Special.zero{}:
      le.one.xc(a, Ref.m(a, x))
    case Nt.Special.succ{}:
      le.one.xc(a, Ref.m(a, x))
    case Nt.Special.wnil{}:
      le.one.xc(a, Ref.m(a, x))
    case Nt.Special.wcon{}:
      le.one.xc(a, Ref.m(a, x))
    case Nt.Special.u32{}:
      le.one.xc(a, Ref.m(a, x))
    case Nt.Special.none{}:
      K.le.of_zero(Nat.add(Nat.mul(6n, a), Ref.m(a, x)))

def count.is.m(+a: Nat, n: Nat, +x: Cd.Ref) ->
  Li.Le(Steps.m(a, Cd.Count.is(n, x)), Nat.add(Nat.mul(6n, a), Ref.m(a, x))):
  match n:
    case 0n:
      le.one.xc(a, Ref.m(a, x))
    case 1n+(+p):
      pick.le(List<&2, Cd.Step>, Nat.is_lt(p, 15n), ss => Steps.m(a, ss),
        [Cd.Step.need{Ma.Op.high{}, x, Cd.Const(47, U32.or(32, U32.from_nat(1n+p)))}],
        Cd.Never(x), Nat.add(Nat.mul(6n, a), Ref.m(a, x)), le.one.xc(a, Ref.m(a, x)), le.one.xc(a, Ref.m(a, x)))

def fields.is.some(+a: Nat, +s0: Nt.Special, +n: Nat, +x: Cd.Ref) ->
  Li.Le(Nat.add(Step.m(a, Bool.pick(Cd.Step, Nat.is_eq(Cd.Special.count(s0), n),
    Cd.Step.hit{Ma.Op.kind{}, x, Cd.Packed()}, Cd.Step.need{Ma.Op.no{Ma.Op.kind{}}, x, Cd.Packed()})), Steps.m(a, Cd.Count.is(n, x))),
    Nat.add(Nat.mul(12n, a), Nat.add(Ref.m(a, x), Ref.m(a, x)))):
  +st = Bool.pick(Cd.Step, Nat.is_eq(Cd.Special.count(s0), n),
    Cd.Step.hit{Ma.Op.kind{}, x, Cd.Packed()}, Cd.Step.need{Ma.Op.no{Ma.Op.kind{}}, x, Cd.Packed()})
  +h1 : Li.Le(Step.m(a, st), Nat.add(Nat.mul(6n, a), Ref.m(a, x))) =
    pick.le(Cd.Step, Nat.is_eq(Cd.Special.count(s0), n), s => Step.m(a, s),
      Cd.Step.hit{Ma.Op.kind{}, x, Cd.Packed()}, Cd.Step.need{Ma.Op.no{Ma.Op.kind{}}, x, Cd.Packed()},
      Nat.add(Nat.mul(6n, a), Ref.m(a, x)),
      Li.lin([a, Ref.m(a, x)], Nil{}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==}, {==}),
      Li.lin([a, Ref.m(a, x)], Nil{}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==}, {==}))
  Li.lin([a, Step.m(a, st), Steps.m(a, Cd.Count.is(n, x)), Ref.m(a, x)],
    [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.v{3n}}},
     Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.v{3n}}}],
    Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{3n}}},
    {==}, (h1, (count.is.m(a, n, x), {==})))

def fields.is.m(+a: Nat, s: Nt.Special, +n: Nat, +x: Cd.Ref) ->
  Li.Le(Steps.m(a, Cd.Fields.is(s, n, x)), Nat.add(Nat.mul(12n, a), Nat.add(Ref.m(a, x), Ref.m(a, x)))):
  match s:
    case Nt.Special.none{}:
      Li.lin([a, Steps.m(a, Cd.Count.is(n, x)), Ref.m(a, x)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.v{2n}}}],
        Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}},
        {==}, (count.is.m(a, n, x), {==}))
    case Nt.Special.zero{}:
      fields.is.some(a, Nt.Special.zero{}, n, x)
    case Nt.Special.succ{}:
      fields.is.some(a, Nt.Special.succ{}, n, x)
    case Nt.Special.wnil{}:
      fields.is.some(a, Nt.Special.wnil{}, n, x)
    case Nt.Special.wcon{}:
      fields.is.some(a, Nt.Special.wcon{}, n, x)
    case Nt.Special.u32{}:
      fields.is.some(a, Nt.Special.u32{}, n, x)

def cell.is.h1(+a: Nat, +x: Nat) ->
  Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(x, Nat.add(a, 1n))), 0n), Nat.add(Nat.mul(6n, a), Nat.add(1n, x))):
  Li.lin([a, x], Nil{},
    Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{1n}}}}, Li.Ex.k{0n}},
    Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, {==}, {==})

def cell.is.h2(+a: Nat, +x: Nat) ->
  Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(x, Nat.add(a, a))), 0n), Nat.add(Nat.mul(6n, a), Nat.add(1n, x))):
  Li.lin([a, x], Nil{},
    Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}}, Li.Ex.k{0n}},
    Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, {==}, {==})

def cell.is.m(+a: Nat, n: Nat, +k: List<&2, Word(8n)>, +x: Cd.Ref) ->
  Li.Le(Steps.m(a, Cd.Cell.is(n, k, x)), Nat.add(Nat.mul(6n, a), Nat.add(1n, Ref.m(a, x)))):
  match n:
    case 0n:
      cell.is.h1(a, Ref.m(a, x))
    case 1n+(+p):
      pick.le(List<&2, Cd.Step>, Nat.is_lt(p, 15n), ss => Steps.m(a, ss),
        [Cd.Step.need{Ma.Op.high{}, x, Cd.Ref.const{Cd.Word32.k{4294967215}, Cd.Word32.high{k, U32.or(32, U32.from_nat(1n+p))}}}],
        Cd.Never(x), Nat.add(Nat.mul(6n, a), Nat.add(1n, Ref.m(a, x))), cell.is.h1(a, Ref.m(a, x)), cell.is.h2(a, Ref.m(a, x)))

def rel.steps.m(+a: Nat, r: Nt.Rel, +x: Cd.Ref, +y: Cd.Ref) ->
  Li.Le(Steps.m(a, Cd.Rel.steps(r, x, y)), Nat.add(Nat.mul(6n, a), Nat.add(Nat.add(Ref.m(a, x), Ref.m(a, x)), Ref.m(a, y)))):
  match r:
    case Nt.Rel.eq{}:
      le.step.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Rel.lt{}:
      le.step.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Rel.bit{}:
      le.step.xc(a, Ref.m(a, x), Ref.m(a, y))

def test.steps.m(+a: Nat, o: Nt.Test, +x: Cd.Ref, +y: Cd.Ref) ->
  Li.Le(Steps.m(a, Cd.Test.steps(o, x, y)), Nat.add(Nat.mul(Test.c(o), a), Nat.add(Test.labs(o), Nat.add(Nat.add(Ref.m(a, x), Ref.m(a, x)), Ref.m(a, y))))):
  match o:
    case Nt.Test.eq{}:
      le.step.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Test.lt{}:
      le.step.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Test.is_ctor{}:
      le.step.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Test.ctor{+k}:
      +s1 = Cd.Special.is(Nt.Special.of(k), x)
      +s2 : List<&2, Cd.Step> = [Cd.Step.need{Ma.Op.kind{}, x, Cd.Label(k)}]
      %Equal.sym(Nat, Steps.m(a, Cd.Steps.join(s1, s2)), Nat.add(Steps.m(a, s1), Steps.m(a, s2)), steps.join.m(a, s1, s2)) :
        Li.Le(_, Nat.add(Nat.mul(12n, a), Nat.add(1n, Nat.add(Nat.add(Ref.m(a, x), Ref.m(a, x)), Ref.m(a, y)))))
      Li.lin([a, Steps.m(a, s1), Ref.m(a, x), Ref.m(a, y)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.v{2n}}}],
        Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}}, Li.Ex.k{0n}}},
        Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}},
        {==}, (special.is.m(a, Nt.Special.of(k), x), {==}))
    case Nt.Test.count{+k, +n}:
      Li.lin([a, Steps.m(a, Cd.Fields.is(Nt.Special.of(k), n, x)), Ref.m(a, x), Ref.m(a, y)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}}}],
        Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}},
        {==}, (fields.is.m(a, Nt.Special.of(k), n, x), {==}))
    case Nt.Test.exact{+k, +n}:
      +s = Nt.Special.of(k)
      +p = Bool.pick(List<&2, Cd.Step>, Nat.is_eq(Cd.Special.count(s), n), Cd.Special.is(s, x), Nil{})
      +c = Cd.Cell.is(n, k, x)
      +hp = pick.le(List<&2, Cd.Step>, Nat.is_eq(Cd.Special.count(s), n), ss => Steps.m(a, ss), Cd.Special.is(s, x), Nil{},
        Nat.add(Nat.mul(6n, a), Ref.m(a, x)), special.is.m(a, s, x), K.le.of_zero(Nat.add(Nat.mul(6n, a), Ref.m(a, x))))
      %Equal.sym(Nat, Steps.m(a, Cd.Steps.join(p, c)), Nat.add(Steps.m(a, p), Steps.m(a, c)), steps.join.m(a, p, c)) :
        Li.Le(_, Nat.add(Nat.mul(12n, a), Nat.add(1n, Nat.add(Nat.add(Ref.m(a, x), Ref.m(a, x)), Ref.m(a, y)))))
      Li.lin([a, Steps.m(a, p), Steps.m(a, c), Ref.m(a, x), Ref.m(a, y)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.v{3n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}}],
        Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}},
        Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}}},
        {==}, (hp, (cell.is.m(a, n, k, x), {==})))
    case Nt.Test.is_pair{}:
      le.step.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Test.pair{_}:
      le.step.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Test.live{}:
      le.step.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Test.fun{}:
      le.step.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Test.exp{}:
      le.step.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Test.is_lab{}:
      le.step.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Test.lab{_}:
      le.step.lab(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Test.same{}:
      le.step.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Test.rfl{}:
      le.step.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Test.nil{}:
      le.step.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Test.con{}:
      le.step.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Test.none{}:
      le.step.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Test.small{}:
      le.step.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Test.bits{}:
      le.step.bits(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Test.num{_}:
      le.step.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Test.rel{+r}:
      rel.steps.m(a, r, x, y)
    case Nt.Test.ptr{}:
      le.step.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Test.data{}:
      le.step.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Test.fwd{}:
      le.step.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Test.arr{}:
      le.step.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Test.unique{}:
      le.step.xc(a, Ref.m(a, x), Ref.m(a, y))

def prim.calc.m(+a: Nat, p: Nt.Prim, +x: Cd.Ref, +y: Cd.Ref) ->
  Li.Le(Calc.m(a, Cd.Prim.calc(p, x, y)), Nat.add(Nat.mul(Prim.c(p), a), Nat.add(Nat.add(Ref.m(a, x), Ref.m(a, x)), Ref.m(a, y)))):
  match p:
    case Nt.Prim.nat_add{}:
      le.calc.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Prim.nat_sub{}:
      le.calc.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Prim.nat_mul{}:
      le.calc.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Prim.nat_double{}:
      le.calc.xx(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Prim.nat_pred{}:
      le.calc.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Prim.nat_div{}:
      le.calc.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Prim.nat_mod{}:
      le.calc.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Prim.u32_add{}:
      le.calc.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Prim.u32_sub{}:
      le.calc.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Prim.u32_mul{}:
      le.calc.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Prim.u32_div{}:
      le.calc.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Prim.u32_mod{}:
      le.calc.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Prim.u32_and{}:
      le.calc.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Prim.u32_or{}:
      le.calc.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Prim.u32_xor{}:
      le.calc.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Prim.u32_not{}:
      le.calc.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Prim.u32_inc{}:
      le.calc.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Prim.u32_shl{}:
      le.calc.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Prim.u32_shr{}:
      le.calc.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Prim.u32_shln{}:
      le.calc.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Prim.u32_shrn{}:
      le.calc.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Prim.u32_to_nat{}:
      le.calc.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Prim.u32_count{_}:
      le.calc.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Prim.u32_from_nat{}:
      le.calc.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Prim.u32_fit{_}:
      le.calc.xcc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Prim.word_u32{_}:
      le.calc.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Prim.word_nat{_}:
      le.calc.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Prim.u32_word{}:
      le.calc.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Prim.word_tail{_}:
      le.calc.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Prim.f32{_}:
      le.calc.xy(a, Ref.m(a, x), Ref.m(a, y))

def op.calc.m(+a: Nat, o: Nt.Op, +x: Cd.Ref, +y: Cd.Ref) ->
  Li.Le(Calc.m(a, Cd.Op.calc(o, x, y)), Nat.add(Nat.mul(Op.c(o), a), Nat.add(Nat.add(Ref.m(a, x), Ref.m(a, x)), Ref.m(a, y)))):
  match o:
    case Nt.Op.q1{}:
      le.calc.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Op.succ{}:
      le.calc.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Op.cons{}:
      le.calc.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Op.snoc{}:
      le.calc.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Op.to_u32{}:
      le.calc.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Op.label{}:
      le.calc.x0(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Op.build{}:
      le.calc.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Op.odd{}:
      le.calc.x0(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Op.data{}:
      le.calc.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Op.prim{+p}:
      prim.calc.m(a, p, x, y)
    case Nt.Op.move{}:
      le.calc.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Op.adr{}:
      le.calc.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Op.fwd{}:
      le.calc.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Op.size{}:
      le.calc.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Op.plus{}:
      le.calc.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Op.minus{}:
      le.calc.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Op.at{}:
      le.calc.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Op.span{}:
      le.calc.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Op.add{}:
      le.calc.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Op.sub{}:
      le.calc.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Op.half{}:
      le.calc.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Op.words{}:
      le.calc.x0(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Op.slot{}:
      le.calc.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Op.left{}:
      le.calc.x0(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Op.right{}:
      le.calc.x0(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Op.from{}:
      le.calc.x0(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Op.count{}:
      le.calc.x0(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Op.arr{}:
      le.calc.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Op.num{}:
      le.calc.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Op.mul{}:
      le.calc.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Op.u32_of_num{}:
      le.calc.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Op.share{}:
      le.calc.xc(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Op.keep{}:
      le.calc.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Op.own{}:
      le.calc.xy(a, Ref.m(a, x), Ref.m(a, y))
    case Nt.Op.fresh{}:
      le.calc.xc(a, Ref.m(a, x), Ref.m(a, y))

def sf.xc(+a: Nat, +x: Nat) -> Li.Le(Nat.add(Nat.mul(4n, a), Nat.add(x, Nat.add(a, a))), Nat.add(Nat.mul(6n, a), x)):
  Li.lin([a, x], Nil{}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==}, {==})

def sf.x0(+a: Nat, +x: Nat) -> Li.Le(Nat.add(Nat.mul(4n, a), Nat.add(x, 0n)), Nat.add(Nat.mul(6n, a), x)):
  Li.lin([a, x], Nil{}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==}, {==})

def special.field.m(+a: Nat, s: Nt.Special, i: Nat, +x: Cd.Ref) ->
  Li.Le(Calc.m(a, Cd.Special.field(s, i, x)), Nat.add(Nat.mul(6n, a), Ref.m(a, x))):
  match s i:
    case Nt.Special.succ{} _:
      sf.xc(a, Ref.m(a, x))
    case Nt.Special.wcon{} 0n:
      sf.x0(a, Ref.m(a, x))
    case Nt.Special.wcon{} 1n+_:
      sf.xc(a, Ref.m(a, x))
    case Nt.Special.zero{} _:
      sf.xc(a, Ref.m(a, x))
    case Nt.Special.wnil{} _:
      sf.xc(a, Ref.m(a, x))
    case Nt.Special.u32{} _:
      sf.xc(a, Ref.m(a, x))
    case Nt.Special.none{} _:
      sf.xc(a, Ref.m(a, x))

def load.put.m(+a: Nat, +x: Cd.Ref, +i: Nat, +d: Nat, +r: Cd.Out) ->
  {Out.m(a, Cd.Load.put(x, i, d, r)) == Nat.add(Nat.add(Nat.mul(6n, a), Ref.m(a, x)), Out.m(a, r)) : Nat}:
  Equal.trans(Nat, Out.m(a, Cd.Load.put(x, i, d, r)),
    Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, x), Nat.add(a, a))), Out.m(a, r)),
    Nat.add(Nat.add(Nat.mul(6n, a), Ref.m(a, x)), Out.m(a, r)),
    give.m(a, Ma.Op.load{}, x, Cd.Num(i), d, r),
    Li.lineq([a, Ref.m(a, x), Out.m(a, r)],
      Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}}, Li.Ex.v{2n}},
      Li.Ex.add{Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, {==}))

def field.put.some(+a: Nat, +s0: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out) ->
  Li.Le(Out.m(a, Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(Cd.Load.put(x, i, d, r)),
    Cd.Calc.put(Cd.Special.field(s0, i, x), d, Cd.Go(Cd.Out.count(r), Cd.Load.put(x, i, d, r))))),
    Nat.add(Nat.add(Nat.mul(22n, a), Nat.mul(3n, Ref.m(a, x))), Out.m(a, r))):
  +cell = Cd.Load.put(x, i, d, r)
  +g = Cd.Go(Cd.Out.count(r), cell)
  +c = Cd.Calc.put(Cd.Special.field(s0, i, x), d, g)
  %Equal.sym(Nat, Out.m(a, Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(cell), c)),
    Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, x), Nat.add(a, a))), Out.m(a, c)),
    test.m(a, Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(cell), c)) :
    Li.Le(_, Nat.add(Nat.add(Nat.mul(22n, a), Nat.mul(3n, Ref.m(a, x))), Out.m(a, r)))
  %Equal.sym(Nat, Out.m(a, c), Nat.add(Calc.m(a, Cd.Special.field(s0, i, x)), Out.m(a, g)),
    calc.put.m(a, Cd.Special.field(s0, i, x), d, g)) :
    Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, x), Nat.add(a, a))), _), Nat.add(Nat.add(Nat.mul(22n, a), Nat.mul(3n, Ref.m(a, x))), Out.m(a, r)))
  %Equal.sym(Nat, Out.m(a, g), Nat.add(Nat.mul(4n, a), Out.m(a, cell)), go.m(a, Cd.Out.count(r), cell)) :
    Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, x), Nat.add(a, a))), Nat.add(Calc.m(a, Cd.Special.field(s0, i, x)), _)),
      Nat.add(Nat.add(Nat.mul(22n, a), Nat.mul(3n, Ref.m(a, x))), Out.m(a, r)))
  %Equal.sym(Nat, Out.m(a, cell), Nat.add(Nat.add(Nat.mul(6n, a), Ref.m(a, x)), Out.m(a, r)), load.put.m(a, x, i, d, r)) :
    Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, x), Nat.add(a, a))), Nat.add(Calc.m(a, Cd.Special.field(s0, i, x)), Nat.add(Nat.mul(4n, a), _))),
      Nat.add(Nat.add(Nat.mul(22n, a), Nat.mul(3n, Ref.m(a, x))), Out.m(a, r)))
  Li.lin([a, Ref.m(a, x), Calc.m(a, Cd.Special.field(s0, i, x)), Out.m(a, r)],
    [Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}],
    Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}},
      Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{3n}}}}},
    Li.Ex.add{Li.Ex.add{Li.Ex.mul{22n, Li.Ex.v{0n}}, Li.Ex.mul{3n, Li.Ex.v{1n}}}, Li.Ex.v{3n}},
    {==}, (special.field.m(a, s0, i, x), {==}))

def field.put.m(+a: Nat, s: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out) ->
  Li.Le(Out.m(a, Cd.Field.put(s, i, x, d, r)), Nat.add(Nat.add(Nat.mul(22n, a), Nat.mul(3n, Ref.m(a, x))), Out.m(a, r))):
  match s:
    case Nt.Special.none{}:
      %Equal.sym(Nat, Out.m(a, Cd.Load.put(x, i, d, r)), Nat.add(Nat.add(Nat.mul(6n, a), Ref.m(a, x)), Out.m(a, r)), load.put.m(a, x, i, d, r)) :
        Li.Le(_, Nat.add(Nat.add(Nat.mul(22n, a), Nat.mul(3n, Ref.m(a, x))), Out.m(a, r)))
      Li.lin([a, Ref.m(a, x), Out.m(a, r)], Nil{},
        Li.Ex.add{Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}},
        Li.Ex.add{Li.Ex.add{Li.Ex.mul{22n, Li.Ex.v{0n}}, Li.Ex.mul{3n, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, {==}, {==})
    case Nt.Special.zero{}:
      field.put.some(a, Nt.Special.zero{}, i, x, d, r)
    case Nt.Special.succ{}:
      field.put.some(a, Nt.Special.succ{}, i, x, d, r)
    case Nt.Special.wnil{}:
      field.put.some(a, Nt.Special.wnil{}, i, x, d, r)
    case Nt.Special.wcon{}:
      field.put.some(a, Nt.Special.wcon{}, i, x, d, r)
    case Nt.Special.u32{}:
      field.put.some(a, Nt.Special.u32{}, i, x, d, r)

# Expressions, argument lists, cells, and instructions
# ----------------------------------------------------

def exp.need.of(+a: Nat, e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out,
  hput: Li.Le(Out.m(a, Cd.Exp.put(e, t, t, r)), Nat.add(Exp.m(a, e), Out.m(a, r)))) ->
  Li.Le(Out.m(a, Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, ok)), r, Cd.Exp.put(e, t, t, r))), Nat.add(Exp.need.m(a, e), Out.m(a, r))):
  match e hput:
    case Nt.Exp.loc{_} _:
      K.le.refl(Out.m(a, r))
    case Nt.Exp.imm{_} _:
      K.le.refl(Out.m(a, r))
    case Nt.Exp.reg{_} _:
      K.le.refl(Out.m(a, r))
    case Nt.Exp.load{+x, +i} hp:
      +e0 : Nt.Exp = Nt.Exp.load{x, i}
      pick.le(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e0, ok)), z => Out.m(a, z), r, Cd.Exp.put(e0, t, t, r), Nat.add(Exp.m(a, e0), Out.m(a, r)),
        Li.lin([Exp.m(a, e0), Out.m(a, r)], Nil{}, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, {==}), hp)
    case Nt.Exp.field{+k, +x, +i} hp:
      +e0 : Nt.Exp = Nt.Exp.field{k, x, i}
      pick.le(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e0, ok)), z => Out.m(a, z), r, Cd.Exp.put(e0, t, t, r), Nat.add(Exp.m(a, e0), Out.m(a, r)),
        Li.lin([Exp.m(a, e0), Out.m(a, r)], Nil{}, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, {==}), hp)
    case Nt.Exp.byte{+x, +y} hp:
      +e0 : Nt.Exp = Nt.Exp.byte{x, y}
      pick.le(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e0, ok)), z => Out.m(a, z), r, Cd.Exp.put(e0, t, t, r), Nat.add(Exp.m(a, e0), Out.m(a, r)),
        Li.lin([Exp.m(a, e0), Out.m(a, r)], Nil{}, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, {==}), hp)
    case Nt.Exp.op{+o, +x, +y} hp:
      +e0 : Nt.Exp = Nt.Exp.op{o, x, y}
      pick.le(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e0, ok)), z => Out.m(a, z), r, Cd.Exp.put(e0, t, t, r), Nat.add(Exp.m(a, e0), Out.m(a, r)),
        Li.lin([Exp.m(a, e0), Out.m(a, r)], Nil{}, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, {==}), hp)
    case Nt.Exp.if{+o, +x, +y, +a0, +b0} hp:
      +e0 : Nt.Exp = Nt.Exp.if{o, x, y, a0, b0}
      pick.le(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e0, ok)), z => Out.m(a, z), r, Cd.Exp.put(e0, t, t, r), Nat.add(Exp.m(a, e0), Out.m(a, r)),
        Li.lin([Exp.m(a, e0), Out.m(a, r)], Nil{}, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, {==}), hp)

def load.inner.m(+a: Nat, x: Nt.Exp, +i: Nat, +d: Nat, +t: Nat, +r: Cd.Out,
  hput: Li.Le(Out.m(a, Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r))), Nat.add(Exp.m(a, x), Out.m(a, Cd.Load.put(Cd.Ref.local{t}, i, d, r))))) ->
  Li.Le(Out.m(a, Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})),
    Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r),
    Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r)))),
    Nat.add(Nat.add(Nat.mul(6n, a), Nat.add(Exp.need.m(a, x), Exp.ref.m(a, x))), Out.m(a, r))):
  match x hput:
    case Nt.Exp.loc{+j} _:
      %Equal.sym(Nat, Out.m(a, Cd.Load.put(Cd.Ref.local{j}, i, d, r)), Nat.add(Nat.add(Nat.mul(6n, a), 0n), Out.m(a, r)), load.put.m(a, Cd.Ref.local{j}, i, d, r)) :
        Li.Le(_, Nat.add(Nat.add(Nat.mul(6n, a), 0n), Out.m(a, r)))
      K.le.refl(Nat.add(Nat.add(Nat.mul(6n, a), 0n), Out.m(a, r)))
    case Nt.Exp.imm{+w} _:
      %Equal.sym(Nat, Out.m(a, Cd.Load.put(Cd.Wd.ref(w), i, d, r)), Nat.add(Nat.add(Nat.mul(6n, a), Ref.m(a, Cd.Wd.ref(w))), Out.m(a, r)), load.put.m(a, Cd.Wd.ref(w), i, d, r)) :
        Li.Le(_, Nat.add(Nat.add(Nat.mul(6n, a), Wd.m(a, w)), Out.m(a, r)))
      %Equal.sym(Nat, Ref.m(a, Cd.Wd.ref(w)), Wd.m(a, w), wd.ref.m(a, w)) :
        Li.Le(Nat.add(Nat.add(Nat.mul(6n, a), _), Out.m(a, r)), Nat.add(Nat.add(Nat.mul(6n, a), Wd.m(a, w)), Out.m(a, r)))
      K.le.refl(Nat.add(Nat.add(Nat.mul(6n, a), Wd.m(a, w)), Out.m(a, r)))
    case Nt.Exp.reg{+j} _:
      %Equal.sym(Nat, Out.m(a, Cd.Load.put(Cd.Ref.reg{U32.add(8, U32.from_nat(j))}, i, d, r)), Nat.add(Nat.add(Nat.mul(6n, a), 0n), Out.m(a, r)), load.put.m(a, Cd.Ref.reg{U32.add(8, U32.from_nat(j))}, i, d, r)) :
        Li.Le(_, Nat.add(Nat.add(Nat.mul(6n, a), 0n), Out.m(a, r)))
      K.le.refl(Nat.add(Nat.add(Nat.mul(6n, a), 0n), Out.m(a, r)))
    case Nt.Exp.load{+x0, +i0} hp:
      +e0 : Nt.Exp = Nt.Exp.load{x0, i0}
      +lp = Cd.Load.put(Cd.Ref.local{t}, i, d, r)
      +hlp : Li.Le(Out.m(a, lp), Nat.add(Nat.add(Nat.mul(6n, a), 0n), Out.m(a, r))) =
        %Equal.sym(Nat, Out.m(a, lp), Nat.add(Nat.add(Nat.mul(6n, a), 0n), Out.m(a, r)), load.put.m(a, Cd.Ref.local{t}, i, d, r)) : Li.Le(_, Nat.add(Nat.add(Nat.mul(6n, a), 0n), Out.m(a, r)))
        K.le.refl(Nat.add(Nat.add(Nat.mul(6n, a), 0n), Out.m(a, r)))
      Li.lin([a, Out.m(a, Cd.Exp.put(e0, t, t, lp)), Out.m(a, lp), Exp.m(a, e0), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.v{4n}}}],
        Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{0n}}}, Li.Ex.v{4n}}, {==}, (hp, (hlp, {==})))
    case Nt.Exp.field{+k0, +x0, +i0} hp:
      +e0 : Nt.Exp = Nt.Exp.field{k0, x0, i0}
      +lp = Cd.Load.put(Cd.Ref.local{t}, i, d, r)
      +hlp : Li.Le(Out.m(a, lp), Nat.add(Nat.add(Nat.mul(6n, a), 0n), Out.m(a, r))) =
        %Equal.sym(Nat, Out.m(a, lp), Nat.add(Nat.add(Nat.mul(6n, a), 0n), Out.m(a, r)), load.put.m(a, Cd.Ref.local{t}, i, d, r)) : Li.Le(_, Nat.add(Nat.add(Nat.mul(6n, a), 0n), Out.m(a, r)))
        K.le.refl(Nat.add(Nat.add(Nat.mul(6n, a), 0n), Out.m(a, r)))
      Li.lin([a, Out.m(a, Cd.Exp.put(e0, t, t, lp)), Out.m(a, lp), Exp.m(a, e0), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.v{4n}}}],
        Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{0n}}}, Li.Ex.v{4n}}, {==}, (hp, (hlp, {==})))
    case Nt.Exp.byte{+x0, +y0} hp:
      +e0 : Nt.Exp = Nt.Exp.byte{x0, y0}
      +lp = Cd.Load.put(Cd.Ref.local{t}, i, d, r)
      +hlp : Li.Le(Out.m(a, lp), Nat.add(Nat.add(Nat.mul(6n, a), 0n), Out.m(a, r))) =
        %Equal.sym(Nat, Out.m(a, lp), Nat.add(Nat.add(Nat.mul(6n, a), 0n), Out.m(a, r)), load.put.m(a, Cd.Ref.local{t}, i, d, r)) : Li.Le(_, Nat.add(Nat.add(Nat.mul(6n, a), 0n), Out.m(a, r)))
        K.le.refl(Nat.add(Nat.add(Nat.mul(6n, a), 0n), Out.m(a, r)))
      Li.lin([a, Out.m(a, Cd.Exp.put(e0, t, t, lp)), Out.m(a, lp), Exp.m(a, e0), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.v{4n}}}],
        Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{0n}}}, Li.Ex.v{4n}}, {==}, (hp, (hlp, {==})))
    case Nt.Exp.op{+o0, +x0, +y0} hp:
      +e0 : Nt.Exp = Nt.Exp.op{o0, x0, y0}
      +lp = Cd.Load.put(Cd.Ref.local{t}, i, d, r)
      +hlp : Li.Le(Out.m(a, lp), Nat.add(Nat.add(Nat.mul(6n, a), 0n), Out.m(a, r))) =
        %Equal.sym(Nat, Out.m(a, lp), Nat.add(Nat.add(Nat.mul(6n, a), 0n), Out.m(a, r)), load.put.m(a, Cd.Ref.local{t}, i, d, r)) : Li.Le(_, Nat.add(Nat.add(Nat.mul(6n, a), 0n), Out.m(a, r)))
        K.le.refl(Nat.add(Nat.add(Nat.mul(6n, a), 0n), Out.m(a, r)))
      Li.lin([a, Out.m(a, Cd.Exp.put(e0, t, t, lp)), Out.m(a, lp), Exp.m(a, e0), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.v{4n}}}],
        Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{0n}}}, Li.Ex.v{4n}}, {==}, (hp, (hlp, {==})))
    case Nt.Exp.if{+o0, +x0, +y0, +a0, +b0} hp:
      +e0 : Nt.Exp = Nt.Exp.if{o0, x0, y0, a0, b0}
      +lp = Cd.Load.put(Cd.Ref.local{t}, i, d, r)
      +hlp : Li.Le(Out.m(a, lp), Nat.add(Nat.add(Nat.mul(6n, a), 0n), Out.m(a, r))) =
        %Equal.sym(Nat, Out.m(a, lp), Nat.add(Nat.add(Nat.mul(6n, a), 0n), Out.m(a, r)), load.put.m(a, Cd.Ref.local{t}, i, d, r)) : Li.Le(_, Nat.add(Nat.add(Nat.mul(6n, a), 0n), Out.m(a, r)))
        K.le.refl(Nat.add(Nat.add(Nat.mul(6n, a), 0n), Out.m(a, r)))
      Li.lin([a, Out.m(a, Cd.Exp.put(e0, t, t, lp)), Out.m(a, lp), Exp.m(a, e0), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.v{4n}}}],
        Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{0n}}}, Li.Ex.v{4n}}, {==}, (hp, (hlp, {==})))

def exp.put.m(+a: Nat, e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out) ->
  Li.Le(Out.m(a, Cd.Exp.put(e, d, t, r)), Nat.add(Exp.m(a, e), Out.m(a, r))):
  match e:
    case Nt.Exp.loc{+i}:
      %Equal.sym(Nat, Out.m(a, Cd.Give(Ma.Op.move{}, Cd.Ref.local{i}, Cd.Ref.any{}, d, r)), Nat.add(Nat.add(Nat.mul(4n, a), 0n), Out.m(a, r)),
        give.m(a, Ma.Op.move{}, Cd.Ref.local{i}, Cd.Ref.any{}, d, r)) : Li.Le(_, Nat.add(Nat.mul(4n, a), Out.m(a, r)))
      Li.lin([a, Out.m(a, r)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==}, {==})
    case Nt.Exp.imm{+w}:
      %Equal.sym(Nat, Out.m(a, Cd.Give(Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, d, r)), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, Cd.Wd.ref(w)), 0n)), Out.m(a, r)),
        give.m(a, Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, d, r)) : Li.Le(_, Nat.add(Nat.add(Nat.mul(4n, a), Wd.m(a, w)), Out.m(a, r)))
      %Equal.sym(Nat, Ref.m(a, Cd.Wd.ref(w)), Wd.m(a, w), wd.ref.m(a, w)) :
        Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(_, 0n)), Out.m(a, r)), Nat.add(Nat.add(Nat.mul(4n, a), Wd.m(a, w)), Out.m(a, r)))
      Li.lin([a, Wd.m(a, w), Out.m(a, r)], Nil{},
        Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Ex.v{2n}},
        Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, {==}, {==})
    case Nt.Exp.reg{+i}:
      %Equal.sym(Nat, Out.m(a, Cd.Give(Ma.Op.move{}, Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, Cd.Ref.any{}, d, r)), Nat.add(Nat.add(Nat.mul(4n, a), 0n), Out.m(a, r)),
        give.m(a, Ma.Op.move{}, Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, Cd.Ref.any{}, d, r)) : Li.Le(_, Nat.add(Nat.mul(4n, a), Out.m(a, r)))
      Li.lin([a, Out.m(a, r)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==}, {==})
    case Nt.Exp.load{+x, +i}:
      +b = Nat.add(Nat.add(Nat.mul(6n, a), Nat.add(Exp.need.m(a, x), Exp.ref.m(a, x))), Out.m(a, r))
      +o1 = Cd.Give(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r)
      +h1 : Li.Le(Out.m(a, o1), b) =
        %Equal.sym(Nat, Out.m(a, o1), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t)), 0n)), Out.m(a, r)),
          give.m(a, Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r)) : Li.Le(_, b)
        %Equal.sym(Nat, Ref.m(a, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t)), 0n, exp.ref.m(a, Nt.Exp.load{x, i}, True{}, t)) :
          Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(_, 0n)), Out.m(a, r)), b)
        Li.lin([a, Exp.need.m(a, x), Exp.ref.m(a, x), Out.m(a, r)], Nil{},
          Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.v{3n}},
          Li.Ex.add{Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}, {==}, {==})
      +o2 = Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r)
      +o3 = Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r))
      pick.le(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.load{x, i}, True{})), o => Out.m(a, o), o1,
        Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), o2, o3), b, h1,
        load.inner.m(a, x, i, d, t, r, exp.put.m(a, x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r))))
    case Nt.Exp.field{+k, +x, +i}:
      +o = Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r)
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), o, Cd.Exp.put(x, t, t, o))
      +ho : Li.Le(Out.m(a, o), Nat.add(Nat.add(Nat.mul(22n, a), Nat.mul(3n, Exp.ref.m(a, x))), Out.m(a, r))) =
        %exp.ref.m(a, x, False{}, t) : Li.Le(Out.m(a, o), Nat.add(Nat.add(Nat.mul(22n, a), Nat.mul(3n, _)), Out.m(a, r)))
        field.put.m(a, Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r)
      Li.lin([a, Out.m(a, p), Out.m(a, o), Exp.need.m(a, x), Exp.ref.m(a, x), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{22n, Li.Ex.v{0n}}, Li.Ex.mul{3n, Li.Ex.v{4n}}}, Li.Ex.v{5n}}}],
        Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{22n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.mul{3n, Li.Ex.v{4n}}}}, Li.Ex.v{5n}},
        {==}, (exp.need.of(a, x, False{}, t, o, exp.put.m(a, x, t, t, o)), (ho, {==})))
    case Nt.Exp.byte{+x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +o = Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r)
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), o, Cd.Exp.put(y, u, u, o))
      +q = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p))
      +ho : Li.Le(Out.m(a, o), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, y))), Out.m(a, r))) =
        %Equal.sym(Nat, Out.m(a, o), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, Cd.Exp.ref(x, True{}, t)), Ref.m(a, Cd.Exp.ref(y, ok, u)))), Out.m(a, r)),
          give.m(a, Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r)) :
          Li.Le(_, Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, y))), Out.m(a, r)))
        %Equal.sym(Nat, Ref.m(a, Cd.Exp.ref(x, True{}, t)), Exp.ref.m(a, x), exp.ref.m(a, x, True{}, t)) :
          Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(_, Ref.m(a, Cd.Exp.ref(y, ok, u)))), Out.m(a, r)),
            Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, y))), Out.m(a, r)))
        %Equal.sym(Nat, Ref.m(a, Cd.Exp.ref(y, ok, u)), Exp.ref.m(a, y), exp.ref.m(a, y, ok, u)) :
          Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), _)), Out.m(a, r)),
            Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, y))), Out.m(a, r)))
        K.le.refl(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, y))), Out.m(a, r)))
      Li.lin([a, Out.m(a, q), Out.m(a, p), Out.m(a, o), Exp.need.m(a, x), Exp.need.m(a, y), Exp.ref.m(a, x), Exp.ref.m(a, y), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{3n}}},
         Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}}, Li.Ex.v{8n}}}],
        Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}}}}, Li.Ex.v{8n}},
        {==}, (exp.need.of(a, x, True{}, t, p, exp.put.m(a, x, t, t, p)), (exp.need.of(a, y, ok, u, o, exp.put.m(a, y, u, u, o)), (ho, {==}))))
    case Nt.Exp.op{+op, +x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +q = Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), d, r)
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q))
      +s = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p))
      +oc = Nat.mul(Op.c(op), a)
      +hq : Li.Le(Out.m(a, q), Nat.add(Nat.add(oc, Nat.add(Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, x)), Exp.ref.m(a, y))), Out.m(a, r))) =
        %Equal.sym(Nat, Out.m(a, q), Nat.add(Calc.m(a, Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u))), Out.m(a, r)),
          calc.put.m(a, Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), d, r)) :
          Li.Le(_, Nat.add(Nat.add(oc, Nat.add(Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, x)), Exp.ref.m(a, y))), Out.m(a, r)))
        +hc : Li.Le(Calc.m(a, Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u))),
                Nat.add(oc, Nat.add(Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, x)), Exp.ref.m(a, y)))) =
          %exp.ref.m(a, x, True{}, t) : Li.Le(Calc.m(a, Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u))), Nat.add(oc, Nat.add(Nat.add(_, _), Exp.ref.m(a, y))))
          %exp.ref.m(a, y, ok, u) : Li.Le(Calc.m(a, Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u))), Nat.add(oc, Nat.add(Nat.add(Ref.m(a, Cd.Exp.ref(x, True{}, t)), Ref.m(a, Cd.Exp.ref(x, True{}, t))), _)))
          op.calc.m(a, op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u))
        Li.lin([oc, Calc.m(a, Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u))), Exp.ref.m(a, x), Exp.ref.m(a, y), Out.m(a, r)],
          [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}}],
          Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}},
          Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}, Li.Ex.v{4n}},
          {==}, (hc, {==}))
      Li.lin([oc, Out.m(a, s), Out.m(a, p), Out.m(a, q), Exp.need.m(a, x), Exp.need.m(a, y), Exp.ref.m(a, x), Exp.ref.m(a, y), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{3n}}},
         Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{6n}}, Li.Ex.v{7n}}}, Li.Ex.v{8n}}}],
        Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{6n}}, Li.Ex.v{7n}}}}}, Li.Ex.v{8n}},
        {==}, (exp.need.of(a, x, True{}, t, p, exp.put.m(a, x, t, t, p)), (exp.need.of(a, y, ok, u, q, exp.put.m(a, y, u, u, q)), (hq, {==}))))
    case Nt.Exp.if{+o, +x, +y, +a0, +b0}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +m = Cd.Exp.put(b0, d, t, r)
      +g = Cd.Go(Cd.Out.count(r), m)
      +h = Cd.Exp.put(a0, d, t, g)
      +q = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q))
      +s = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p))
      +tc = Nat.mul(Test.c(o), a)
      +hg : Li.Le(Out.m(a, g), Nat.add(Nat.mul(4n, a), Nat.add(Exp.m(a, b0), Out.m(a, r)))) =
        %Equal.sym(Nat, Out.m(a, g), Nat.add(Nat.mul(4n, a), Out.m(a, m)), go.m(a, Cd.Out.count(r), m)) :
          Li.Le(_, Nat.add(Nat.mul(4n, a), Nat.add(Exp.m(a, b0), Out.m(a, r))))
        K.le.mono(Nat.mul(4n, a), Out.m(a, m), Nat.add(Exp.m(a, b0), Out.m(a, r)), exp.put.m(a, b0, d, t, r))
      +ht : Li.Le(Steps.m(a, Cd.Test.steps(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u))),
              Nat.add(tc, Nat.add(Test.labs(o), Nat.add(Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, x)), Exp.ref.m(a, y))))) =
        %exp.ref.m(a, x, True{}, t) : Li.Le(Steps.m(a, Cd.Test.steps(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u))), Nat.add(tc, Nat.add(Test.labs(o), Nat.add(Nat.add(_, _), Exp.ref.m(a, y)))))
        %exp.ref.m(a, y, ok, u) : Li.Le(Steps.m(a, Cd.Test.steps(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u))), Nat.add(tc, Nat.add(Test.labs(o), Nat.add(Nat.add(Ref.m(a, Cd.Exp.ref(x, True{}, t)), Ref.m(a, Cd.Exp.ref(x, True{}, t))), _))))
        test.steps.m(a, o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u))
      +hq : Li.Le(Out.m(a, q), Nat.add(Nat.mul(4n, a), Nat.add(tc, Nat.add(Test.labs(o), Nat.add(Nat.add(Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, x)), Exp.ref.m(a, y)), Nat.add(Exp.m(a, a0), Nat.add(Exp.m(a, b0), Out.m(a, r)))))))) =
        %Equal.sym(Nat, Out.m(a, q), Nat.add(Steps.m(a, Cd.Test.steps(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u))), Out.m(a, h)),
          steps.put.m(a, Cd.Test.steps(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)) :
          Li.Le(_, Nat.add(Nat.mul(4n, a), Nat.add(tc, Nat.add(Test.labs(o), Nat.add(Nat.add(Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, x)), Exp.ref.m(a, y)), Nat.add(Exp.m(a, a0), Nat.add(Exp.m(a, b0), Out.m(a, r))))))))
        Li.lin([a, tc, Steps.m(a, Cd.Test.steps(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u))), Out.m(a, h), Out.m(a, g), Test.labs(o), Exp.ref.m(a, x), Exp.ref.m(a, y), Exp.m(a, a0), Exp.m(a, b0), Out.m(a, r)],
          [Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{6n}}, Li.Ex.v{7n}}}}},
           Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{4n}}},
           Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.v{10n}}}}],
          Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}},
          Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{6n}}, Li.Ex.v{7n}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.v{10n}}}}}}},
          {==}, (ht, (exp.put.m(a, a0, d, t, g), (hg, {==}))))
      Li.lin([a, tc, Out.m(a, s), Out.m(a, p), Out.m(a, q), Test.labs(o), Exp.ref.m(a, x), Exp.ref.m(a, y), Exp.need.m(a, x), Exp.need.m(a, y), Exp.m(a, a0), Exp.m(a, b0), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{3n}}},
         Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.v{4n}}},
         Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{6n}}, Li.Ex.v{7n}}, Li.Ex.add{Li.Ex.v{10n}, Li.Ex.add{Li.Ex.v{11n}, Li.Ex.v{12n}}}}}}}}],
        Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{6n}}, Li.Ex.v{7n}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.add{Li.Ex.v{10n}, Li.Ex.v{11n}}}}}}}}, Li.Ex.v{12n}},
        {==}, (exp.need.of(a, x, True{}, t, p, exp.put.m(a, x, t, t, p)), (exp.need.of(a, y, ok, u, q, exp.put.m(a, y, u, u, q)), (hq, {==}))))

def exp.need.m(+a: Nat, +e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out) ->
  Li.Le(Out.m(a, Cd.Exp.need(e, ok, t, r)), Nat.add(Exp.need.m(a, e), Out.m(a, r))):
  exp.need.of(a, e, ok, t, r, exp.put.m(a, e, t, t, r))

def args.one.m(+a: Nat, +one: Ma.Op, +x: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out) ->
  Li.Le(Out.m(a, Cd.Args.one(one, x, i, t, r)), Nat.add(Nat.add(Nat.mul(2n, a), Exp.arg.m(a, x)), Out.m(a, r))):
  +p = Cd.Put(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r)
  +hp : Li.Le(Out.m(a, p), Nat.add(Nat.add(Nat.mul(4n, a), Exp.ref.m(a, x)), Out.m(a, r))) =
    %Equal.sym(Nat, Out.m(a, p), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, Cd.Exp.ref(x, True{}, t)), 0n)), Out.m(a, r)), put.m(a, one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r)) :
      Li.Le(_, Nat.add(Nat.add(Nat.mul(4n, a), Exp.ref.m(a, x)), Out.m(a, r)))
    %Equal.sym(Nat, Ref.m(a, Cd.Exp.ref(x, True{}, t)), Exp.ref.m(a, x), exp.ref.m(a, x, True{}, t)) :
      Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(_, 0n)), Out.m(a, r)), Nat.add(Nat.add(Nat.mul(4n, a), Exp.ref.m(a, x)), Out.m(a, r)))
    Li.lin([a, Exp.ref.m(a, x), Out.m(a, r)], Nil{},
      Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Ex.v{2n}},
      Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, {==}, {==})
  Li.lin([a, Out.m(a, Cd.Exp.need(x, True{}, t, p)), Out.m(a, p), Exp.need.m(a, x), Exp.ref.m(a, x), Out.m(a, r)],
    [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}},
     Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{4n}}, Li.Ex.v{5n}}}],
    Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, Li.Ex.v{5n}},
    {==}, (exp.need.m(a, x, True{}, t, p), (hp, {==})))

def args.two.m(+a: Nat, +two: Ma.Op, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out) ->
  Li.Le(Out.m(a, Cd.Args.two(two, x, y, i, t, r)), Nat.add(Exp.arg.m(a, x), Nat.add(Exp.arg.m(a, y), Out.m(a, r)))):
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  +p = Cd.Put(two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r)
  +q = Cd.Exp.need(y, ok, u, p)
  +hp : Li.Le(Out.m(a, p), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, y))), Out.m(a, r))) =
    %Equal.sym(Nat, Out.m(a, p), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, Cd.Exp.ref(x, True{}, t)), Ref.m(a, Cd.Exp.ref(y, ok, u)))), Out.m(a, r)),
      put.m(a, two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r)) :
      Li.Le(_, Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, y))), Out.m(a, r)))
    %Equal.sym(Nat, Ref.m(a, Cd.Exp.ref(x, True{}, t)), Exp.ref.m(a, x), exp.ref.m(a, x, True{}, t)) :
      Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(_, Ref.m(a, Cd.Exp.ref(y, ok, u)))), Out.m(a, r)),
        Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, y))), Out.m(a, r)))
    %Equal.sym(Nat, Ref.m(a, Cd.Exp.ref(y, ok, u)), Exp.ref.m(a, y), exp.ref.m(a, y, ok, u)) :
      Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), _)), Out.m(a, r)),
        Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, y))), Out.m(a, r)))
    K.le.refl(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, y))), Out.m(a, r)))
  Li.lin([a, Out.m(a, Cd.Exp.need(x, True{}, t, q)), Out.m(a, q), Out.m(a, p), Exp.need.m(a, x), Exp.ref.m(a, x), Exp.need.m(a, y), Exp.ref.m(a, y), Out.m(a, r)],
    [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{2n}}},
     Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{3n}}},
     Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{7n}}}, Li.Ex.v{8n}}}],
    Li.Ex.v{1n},
    Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}}, Li.Ex.v{8n}}},
    {==}, (exp.need.m(a, x, True{}, t, q), (exp.need.m(a, y, ok, u, p), (hp, {==}))))

def jump.put.m(+a: Nat, es: List<&2, Nt.Exp>, +f: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out, +hf: {W32.m(a, f) == a : Nat}) ->
  Li.Le(Out.m(a, Cd.Jump.put(es, f, i, t, r)), Nat.add(Nat.add(Nat.mul(4n, a), Exps.m(a, es)), Out.m(a, r))):
  match es:
    case Nil{}:
      %Equal.sym(Nat, Out.m(a, Cd.Last(Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0n, f, r)),
        Nat.add(Nat.add(Nat.mul(3n, a), Nat.add(W32.m(a, f), 0n)), Out.m(a, r)),
        last.m(a, Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0n, f, r)) : Li.Le(_, Nat.add(Nat.add(Nat.mul(4n, a), 0n), Out.m(a, r)))
      %Equal.sym(Nat, W32.m(a, f), a, hf) : Li.Le(Nat.add(Nat.add(Nat.mul(3n, a), Nat.add(_, 0n)), Out.m(a, r)), Nat.add(Nat.add(Nat.mul(4n, a), 0n), Out.m(a, r)))
      Li.lin([a, Out.m(a, r)], Nil{},
        Li.Ex.add{Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.v{1n}},
        Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.v{1n}}, {==}, {==})
    case Con{+x, Nil{}}:
      +p = Cd.Last(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r)
      +hp : Li.Le(Out.m(a, p), Nat.add(Nat.add(Nat.mul(4n, a), Exp.ref.m(a, x)), Out.m(a, r))) =
        %Equal.sym(Nat, Out.m(a, p), Nat.add(Nat.add(Nat.mul(3n, a), Nat.add(W32.m(a, f), Nat.add(Ref.m(a, Cd.Exp.ref(x, False{}, t)), 0n))), Out.m(a, r)),
          last.m(a, Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r)) : Li.Le(_, Nat.add(Nat.add(Nat.mul(4n, a), Exp.ref.m(a, x)), Out.m(a, r)))
        %Equal.sym(Nat, W32.m(a, f), a, hf) : Li.Le(Nat.add(Nat.add(Nat.mul(3n, a), Nat.add(_, Nat.add(Ref.m(a, Cd.Exp.ref(x, False{}, t)), 0n))), Out.m(a, r)), Nat.add(Nat.add(Nat.mul(4n, a), Exp.ref.m(a, x)), Out.m(a, r)))
        %Equal.sym(Nat, Ref.m(a, Cd.Exp.ref(x, False{}, t)), Exp.ref.m(a, x), exp.ref.m(a, x, False{}, t)) : Li.Le(Nat.add(Nat.add(Nat.mul(3n, a), Nat.add(a, Nat.add(_, 0n))), Out.m(a, r)), Nat.add(Nat.add(Nat.mul(4n, a), Exp.ref.m(a, x)), Out.m(a, r)))
        Li.lin([a, Exp.ref.m(a, x), Out.m(a, r)], Nil{},
          Li.Ex.add{Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}}, Li.Ex.v{2n}},
          Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, {==}, {==})
      Li.lin([a, Out.m(a, Cd.Exp.need(x, False{}, t, p)), Out.m(a, p), Exp.need.m(a, x), Exp.ref.m(a, x), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{4n}}, Li.Ex.v{5n}}}],
        Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Ex.k{0n}}}, Li.Ex.v{5n}},
        {==}, (exp.need.m(a, x, False{}, t, p), (hp, {==})))
    case Con{+x, Con{+y, Nil{}}}:
      +u = Cd.Exp.next(x, False{}, t)
      +p = Cd.Last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r)
      +q = Cd.Exp.need(y, False{}, u, p)
      +hp : Li.Le(Out.m(a, p), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, y))), Out.m(a, r))) =
        %Equal.sym(Nat, Out.m(a, p), Nat.add(Nat.add(Nat.mul(3n, a), Nat.add(W32.m(a, f), Nat.add(Ref.m(a, Cd.Exp.ref(x, False{}, t)), Ref.m(a, Cd.Exp.ref(y, False{}, u))))), Out.m(a, r)),
          last.m(a, Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r)) : Li.Le(_, Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, y))), Out.m(a, r)))
        %Equal.sym(Nat, W32.m(a, f), a, hf) : Li.Le(Nat.add(Nat.add(Nat.mul(3n, a), Nat.add(_, Nat.add(Ref.m(a, Cd.Exp.ref(x, False{}, t)), Ref.m(a, Cd.Exp.ref(y, False{}, u))))), Out.m(a, r)), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, y))), Out.m(a, r)))
        %Equal.sym(Nat, Ref.m(a, Cd.Exp.ref(x, False{}, t)), Exp.ref.m(a, x), exp.ref.m(a, x, False{}, t)) : Li.Le(Nat.add(Nat.add(Nat.mul(3n, a), Nat.add(a, Nat.add(_, Ref.m(a, Cd.Exp.ref(y, False{}, u))))), Out.m(a, r)), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, y))), Out.m(a, r)))
        %Equal.sym(Nat, Ref.m(a, Cd.Exp.ref(y, False{}, u)), Exp.ref.m(a, y), exp.ref.m(a, y, False{}, u)) : Li.Le(Nat.add(Nat.add(Nat.mul(3n, a), Nat.add(a, Nat.add(Exp.ref.m(a, x), _))), Out.m(a, r)), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, y))), Out.m(a, r)))
        Li.lin([a, Exp.ref.m(a, x), Exp.ref.m(a, y), Out.m(a, r)], Nil{},
          Li.Ex.add{Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}},
          Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}, {==}, {==})
      Li.lin([a, Out.m(a, Cd.Exp.need(x, False{}, t, q)), Out.m(a, q), Out.m(a, p), Exp.need.m(a, x), Exp.ref.m(a, x), Exp.need.m(a, y), Exp.ref.m(a, y), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{3n}}},
         Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{7n}}}, Li.Ex.v{8n}}}],
        Li.Ex.v{1n},
        Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}}, Li.Ex.k{0n}}}}, Li.Ex.v{8n}},
        {==}, (exp.need.m(a, x, False{}, t, q), (exp.need.m(a, y, False{}, u, p), (hp, {==}))))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +sub = Cd.Jump.put(Con{z, rest}, f, 2n+i, t, r)
      Li.lin([a, Out.m(a, Cd.Args.two(Ma.Op.arg_two{}, x, y, i, t, sub)), Out.m(a, sub), Exp.arg.m(a, x), Exp.arg.m(a, y), Exps.m(a, Con{z, rest}), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{2n}}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{5n}}, Li.Ex.v{6n}}}],
        Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}, Li.Ex.v{6n}},
        {==}, (args.two.m(a, Ma.Op.arg_two{}, x, y, i, t, sub), (jump.put.m(a, Con{z, rest}, f, 2n+i, t, r, hf), {==})))

def goto.one.m(+a: Nat, +y: Nt.Exp, +g: Nt.Exp, +n: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out, +hn: {W32.m(a, n) == a : Nat}) ->
  Li.Le(Out.m(a, Cd.Goto.put(Con{y, Nil{}}, g, n, i, t, r)), Nat.add(Nat.add(Exp.arg.m(a, g), Exp.arg.m(a, y)), Out.m(a, r))):
  +u = Cd.Exp.next(g, False{}, t)
  +p = Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n, r)
  +q = Cd.Exp.need(y, False{}, u, p)
  +hp : Li.Le(Out.m(a, p), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, g), Exp.ref.m(a, y))), Out.m(a, r))) =
    %Equal.sym(Nat, Out.m(a, p), Nat.add(Nat.add(Nat.mul(3n, a), Nat.add(W32.m(a, n), Nat.add(Ref.m(a, Cd.Exp.ref(g, False{}, t)), Ref.m(a, Cd.Exp.ref(y, False{}, u))))), Out.m(a, r)),
      last.m(a, Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n, r)) : Li.Le(_, Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, g), Exp.ref.m(a, y))), Out.m(a, r)))
    %Equal.sym(Nat, W32.m(a, n), a, hn) : Li.Le(Nat.add(Nat.add(Nat.mul(3n, a), Nat.add(_, Nat.add(Ref.m(a, Cd.Exp.ref(g, False{}, t)), Ref.m(a, Cd.Exp.ref(y, False{}, u))))), Out.m(a, r)), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, g), Exp.ref.m(a, y))), Out.m(a, r)))
    %Equal.sym(Nat, Ref.m(a, Cd.Exp.ref(g, False{}, t)), Exp.ref.m(a, g), exp.ref.m(a, g, False{}, t)) : Li.Le(Nat.add(Nat.add(Nat.mul(3n, a), Nat.add(a, Nat.add(_, Ref.m(a, Cd.Exp.ref(y, False{}, u))))), Out.m(a, r)), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, g), Exp.ref.m(a, y))), Out.m(a, r)))
    %Equal.sym(Nat, Ref.m(a, Cd.Exp.ref(y, False{}, u)), Exp.ref.m(a, y), exp.ref.m(a, y, False{}, u)) : Li.Le(Nat.add(Nat.add(Nat.mul(3n, a), Nat.add(a, Nat.add(Exp.ref.m(a, g), _))), Out.m(a, r)), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, g), Exp.ref.m(a, y))), Out.m(a, r)))
    Li.lin([a, Exp.ref.m(a, g), Exp.ref.m(a, y), Out.m(a, r)], Nil{},
      Li.Ex.add{Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}},
      Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}, {==}, {==})
  Li.lin([a, Out.m(a, Cd.Exp.need(g, False{}, t, q)), Out.m(a, q), Out.m(a, p), Exp.need.m(a, g), Exp.ref.m(a, g), Exp.need.m(a, y), Exp.ref.m(a, y), Out.m(a, r)],
    [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{2n}}},
     Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{3n}}},
     Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{7n}}}, Li.Ex.v{8n}}}],
    Li.Ex.v{1n},
    Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}}}, Li.Ex.v{8n}},
    {==}, (exp.need.m(a, g, False{}, t, q), (exp.need.m(a, y, False{}, u, p), (hp, {==}))))

def goto.put.m(+a: Nat, es: List<&2, Nt.Exp>, +g: Nt.Exp, +n: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out, +hn: {W32.m(a, n) == a : Nat}) ->
  Li.Le(Out.m(a, Cd.Goto.put(es, g, n, i, t, r)), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.arg.m(a, g), Exps.m(a, es))), Out.m(a, r))):
  match es:
    case Nil{}:
      +p = Cd.Last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n, r)
      +hp : Li.Le(Out.m(a, p), Nat.add(Nat.add(Nat.mul(4n, a), Exp.ref.m(a, g)), Out.m(a, r))) =
        %Equal.sym(Nat, Out.m(a, p), Nat.add(Nat.add(Nat.mul(3n, a), Nat.add(W32.m(a, n), Nat.add(Ref.m(a, Cd.Exp.ref(g, False{}, t)), 0n))), Out.m(a, r)),
          last.m(a, Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n, r)) : Li.Le(_, Nat.add(Nat.add(Nat.mul(4n, a), Exp.ref.m(a, g)), Out.m(a, r)))
        %Equal.sym(Nat, W32.m(a, n), a, hn) : Li.Le(Nat.add(Nat.add(Nat.mul(3n, a), Nat.add(_, Nat.add(Ref.m(a, Cd.Exp.ref(g, False{}, t)), 0n))), Out.m(a, r)), Nat.add(Nat.add(Nat.mul(4n, a), Exp.ref.m(a, g)), Out.m(a, r)))
        %Equal.sym(Nat, Ref.m(a, Cd.Exp.ref(g, False{}, t)), Exp.ref.m(a, g), exp.ref.m(a, g, False{}, t)) : Li.Le(Nat.add(Nat.add(Nat.mul(3n, a), Nat.add(a, Nat.add(_, 0n))), Out.m(a, r)), Nat.add(Nat.add(Nat.mul(4n, a), Exp.ref.m(a, g)), Out.m(a, r)))
        Li.lin([a, Exp.ref.m(a, g), Out.m(a, r)], Nil{},
          Li.Ex.add{Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}}, Li.Ex.v{2n}},
          Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, {==}, {==})
      Li.lin([a, Out.m(a, Cd.Exp.need(g, False{}, t, p)), Out.m(a, p), Exp.need.m(a, g), Exp.ref.m(a, g), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{4n}}, Li.Ex.v{5n}}}],
        Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Ex.k{0n}}}, Li.Ex.v{5n}},
        {==}, (exp.need.m(a, g, False{}, t, p), (hp, {==})))
    case Con{+y, Nil{}}:
      Li.lin([a, Out.m(a, Cd.Goto.put(Con{y, Nil{}}, g, n, i, t, r)), Exp.arg.m(a, g), Exp.arg.m(a, y), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}}],
        Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{0n}}}}, Li.Ex.v{4n}},
        {==}, (goto.one.m(a, y, g, n, i, t, r, hn), {==}))
    case Con{+x, Con{+y, Nil{}}}:
      +sub = Cd.Goto.put(Con{y, Nil{}}, g, n, 1n+i, t, r)
      Li.lin([a, Out.m(a, Cd.Args.one(Ma.Op.arg{}, x, i, t, sub)), Out.m(a, sub), Exp.arg.m(a, g), Exp.arg.m(a, x), Exp.arg.m(a, y), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{4n}}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{5n}}, Li.Ex.v{6n}}}],
        Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.k{0n}}}}}, Li.Ex.v{6n}},
        {==}, (args.one.m(a, Ma.Op.arg{}, x, i, t, sub), (goto.one.m(a, y, g, n, 1n+i, t, r, hn), {==})))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +sub = Cd.Goto.put(Con{z, rest}, g, n, 2n+i, t, r)
      Li.lin([a, Out.m(a, Cd.Args.two(Ma.Op.arg_two{}, x, y, i, t, sub)), Out.m(a, sub), Exp.arg.m(a, g), Exp.arg.m(a, x), Exp.arg.m(a, y), Exps.m(a, Con{z, rest}), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{6n}}}, Li.Ex.v{7n}}}],
        Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}}, Li.Ex.v{7n}},
        {==}, (args.two.m(a, Ma.Op.arg_two{}, x, y, i, t, sub), (goto.put.m(a, Con{z, rest}, g, n, 2n+i, t, r, hn), {==})))

def call.one.m(+a: Nat, +x: Nt.Exp, +f: Cd.Ref, +d: Nat, +i: Nat, +t: Nat, +r: Cd.Out, +hf: {Ref.m(a, f) == Nat.add(a, a) : Nat}) ->
  Li.Le(Out.m(a, Cd.Call.put(Con{x, Nil{}}, f, d, i, t, r)), Nat.add(Nat.add(Nat.mul(4n, a), Exp.arg.m(a, x)), Out.m(a, r))):
  +p = Cd.Last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r)
  +u = Cd.Out.uses(p, d)
  +hu : Li.Le(Out.m(a, u), Nat.add(Nat.add(Nat.mul(6n, a), Exp.ref.m(a, x)), Out.m(a, r))) =
    %Equal.sym(Nat, Out.m(a, u), Out.m(a, p), out.uses.m(a, p, d)) : Li.Le(_, Nat.add(Nat.add(Nat.mul(6n, a), Exp.ref.m(a, x)), Out.m(a, r)))
    %Equal.sym(Nat, Out.m(a, p), Nat.add(Nat.add(Nat.mul(3n, a), Nat.add(a, Nat.add(Ref.m(a, Cd.Exp.ref(x, False{}, t)), Ref.m(a, f)))), Out.m(a, r)),
      last.m(a, Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r)) : Li.Le(_, Nat.add(Nat.add(Nat.mul(6n, a), Exp.ref.m(a, x)), Out.m(a, r)))
    %Equal.sym(Nat, Ref.m(a, f), Nat.add(a, a), hf) : Li.Le(Nat.add(Nat.add(Nat.mul(3n, a), Nat.add(a, Nat.add(Ref.m(a, Cd.Exp.ref(x, False{}, t)), _))), Out.m(a, r)), Nat.add(Nat.add(Nat.mul(6n, a), Exp.ref.m(a, x)), Out.m(a, r)))
    %Equal.sym(Nat, Ref.m(a, Cd.Exp.ref(x, False{}, t)), Exp.ref.m(a, x), exp.ref.m(a, x, False{}, t)) : Li.Le(Nat.add(Nat.add(Nat.mul(3n, a), Nat.add(a, Nat.add(_, Nat.add(a, a)))), Out.m(a, r)), Nat.add(Nat.add(Nat.mul(6n, a), Exp.ref.m(a, x)), Out.m(a, r)))
    Li.lin([a, Exp.ref.m(a, x), Out.m(a, r)], Nil{},
      Li.Ex.add{Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}}}, Li.Ex.v{2n}},
      Li.Ex.add{Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, {==}, {==})
  Li.lin([a, Out.m(a, Cd.Exp.need(x, False{}, t, u)), Out.m(a, u), Exp.need.m(a, x), Exp.ref.m(a, x), Out.m(a, r)],
    [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}},
     Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.v{4n}}, Li.Ex.v{5n}}}],
    Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, Li.Ex.v{5n}},
    {==}, (exp.need.m(a, x, False{}, t, u), (hu, {==})))

def call.put.m(+a: Nat, es: List<&2, Nt.Exp>, +f: Cd.Ref, +d: Nat, +i: Nat, +t: Nat, +r: Cd.Out, +hf: {Ref.m(a, f) == Nat.add(a, a) : Nat}) ->
  Li.Le(Out.m(a, Cd.Call.put(es, f, d, i, t, r)), Nat.add(Nat.add(Nat.mul(6n, a), Exps.m(a, es)), Out.m(a, r))):
  match es:
    case Nil{}:
      +p = Cd.Last(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r)
      %Equal.sym(Nat, Out.m(a, Cd.Out.uses(p, d)), Out.m(a, p), out.uses.m(a, p, d)) : Li.Le(_, Nat.add(Nat.add(Nat.mul(6n, a), 0n), Out.m(a, r)))
      %Equal.sym(Nat, Out.m(a, p), Nat.add(Nat.add(Nat.mul(3n, a), Nat.add(a, Ref.m(a, f))), Out.m(a, r)), last.m(a, Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r)) : Li.Le(_, Nat.add(Nat.add(Nat.mul(6n, a), 0n), Out.m(a, r)))
      %Equal.sym(Nat, Ref.m(a, f), Nat.add(a, a), hf) : Li.Le(Nat.add(Nat.add(Nat.mul(3n, a), Nat.add(a, _)), Out.m(a, r)), Nat.add(Nat.add(Nat.mul(6n, a), 0n), Out.m(a, r)))
      Li.lin([a, Out.m(a, r)], Nil{},
        Li.Ex.add{Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}}, Li.Ex.v{1n}},
        Li.Ex.add{Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.v{1n}}, {==}, {==})
    case Con{+x, Nil{}}:
      Li.lin([a, Out.m(a, Cd.Call.put(Con{x, Nil{}}, f, d, i, t, r)), Exp.arg.m(a, x), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}],
        Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{0n}}}, Li.Ex.v{3n}},
        {==}, (call.one.m(a, x, f, d, i, t, r, hf), {==}))
    case Con{+x, Con{+y, Nil{}}}:
      +sub = Cd.Call.put(Con{y, Nil{}}, f, d, 1n+i, t, r)
      Li.lin([a, Out.m(a, Cd.Args.one(Ma.Op.call_arg{}, x, i, t, sub)), Out.m(a, sub), Exp.arg.m(a, x), Exp.arg.m(a, y), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{3n}}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{4n}}, Li.Ex.v{5n}}}],
        Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{0n}}}}, Li.Ex.v{5n}},
        {==}, (args.one.m(a, Ma.Op.call_arg{}, x, i, t, sub), (call.one.m(a, y, f, d, 1n+i, t, r, hf), {==})))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +sub = Cd.Call.put(Con{z, rest}, f, d, 2n+i, t, r)
      Li.lin([a, Out.m(a, Cd.Args.two(Ma.Op.call_arg_two{}, x, y, i, t, sub)), Out.m(a, sub), Exp.arg.m(a, x), Exp.arg.m(a, y), Exps.m(a, Con{z, rest}), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{2n}}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.v{5n}}, Li.Ex.v{6n}}}],
        Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}, Li.Ex.v{6n}},
        {==}, (args.two.m(a, Ma.Op.call_arg_two{}, x, y, i, t, sub), (call.put.m(a, Con{z, rest}, f, d, 2n+i, t, r, hf), {==})))

def exps.need.m(+a: Nat, es: List<&2, Nt.Exp>, +t: Nat, +r: Cd.Out) ->
  Li.Le(Out.m(a, Cd.Exps.need(es, t, r)), Nat.add(Exps.only.m(a, es), Out.m(a, r))):
  match es:
    case Nil{}:
      K.le.refl(Out.m(a, r))
    case Con{+e, +rest}:
      +sub = Cd.Exps.need(rest, Cd.Exp.next(e, False{}, t), r)
      Li.lin([Out.m(a, Cd.Exp.need(e, False{}, t, sub)), Out.m(a, sub), Exp.need.m(a, e), Exps.only.m(a, rest), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.v{4n}},
        {==}, (exp.need.m(a, e, False{}, t, sub), (exps.need.m(a, rest, Cd.Exp.next(e, False{}, t), r), {==})))

def fields.put.m(+a: Nat, es: List<&2, Nt.Exp>, +i: Nat, +t: Nat, +r: Cd.Out) ->
  Li.Le(Out.m(a, Cd.Fields.put(es, i, t, r)), Nat.add(Nat.add(Nat.mul(2n, a), Exps.refs.m(a, es)), Out.m(a, r))):
  match es:
    case Nil{}:
      Li.lin([a, Out.m(a, r)], Nil{}, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.v{1n}}, {==}, {==})
    case Con{+x, Nil{}}:
      %Equal.sym(Nat, Out.m(a, Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, r)),
        Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, Cd.Exp.ref(x, False{}, t)), 0n)), Out.m(a, r)),
        put.m(a, Ma.Op.cell{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, r)) : Li.Le(_, Nat.add(Nat.add(Nat.mul(2n, a), Nat.add(Nat.add(Nat.mul(2n, a), Exp.ref.m(a, x)), 0n)), Out.m(a, r)))
      %Equal.sym(Nat, Ref.m(a, Cd.Exp.ref(x, False{}, t)), Exp.ref.m(a, x), exp.ref.m(a, x, False{}, t)) :
        Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(_, 0n)), Out.m(a, r)), Nat.add(Nat.add(Nat.mul(2n, a), Nat.add(Nat.add(Nat.mul(2n, a), Exp.ref.m(a, x)), 0n)), Out.m(a, r)))
      Li.lin([a, Exp.ref.m(a, x), Out.m(a, r)], Nil{},
        Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Ex.v{2n}},
        Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.k{0n}}}, Li.Ex.v{2n}}, {==}, {==})
    case Con{+x, Con{+y, +rest}}:
      +u = Cd.Exp.next(x, False{}, t)
      +v = Cd.Exp.next(y, False{}, u)
      +sub = Cd.Fields.put(rest, 2n+i, v, r)
      %Equal.sym(Nat, Out.m(a, Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, sub)),
        Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, Cd.Exp.ref(x, False{}, t)), Ref.m(a, Cd.Exp.ref(y, False{}, u)))), Out.m(a, sub)),
        put.m(a, Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, sub)) :
        Li.Le(_, Nat.add(Nat.add(Nat.mul(2n, a), Nat.add(Nat.add(Nat.mul(2n, a), Exp.ref.m(a, x)), Nat.add(Nat.add(Nat.mul(2n, a), Exp.ref.m(a, y)), Exps.refs.m(a, rest)))), Out.m(a, r)))
      %Equal.sym(Nat, Ref.m(a, Cd.Exp.ref(x, False{}, t)), Exp.ref.m(a, x), exp.ref.m(a, x, False{}, t)) :
        Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(_, Ref.m(a, Cd.Exp.ref(y, False{}, u)))), Out.m(a, sub)),
          Nat.add(Nat.add(Nat.mul(2n, a), Nat.add(Nat.add(Nat.mul(2n, a), Exp.ref.m(a, x)), Nat.add(Nat.add(Nat.mul(2n, a), Exp.ref.m(a, y)), Exps.refs.m(a, rest)))), Out.m(a, r)))
      %Equal.sym(Nat, Ref.m(a, Cd.Exp.ref(y, False{}, u)), Exp.ref.m(a, y), exp.ref.m(a, y, False{}, u)) :
        Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), _)), Out.m(a, sub)),
          Nat.add(Nat.add(Nat.mul(2n, a), Nat.add(Nat.add(Nat.mul(2n, a), Exp.ref.m(a, x)), Nat.add(Nat.add(Nat.mul(2n, a), Exp.ref.m(a, y)), Exps.refs.m(a, rest)))), Out.m(a, r)))
      Li.lin([a, Out.m(a, sub), Exp.ref.m(a, x), Exp.ref.m(a, y), Exps.refs.m(a, rest), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{4n}}, Li.Ex.v{5n}}}],
        Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.v{1n}},
        Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{3n}}, Li.Ex.v{4n}}}}, Li.Ex.v{5n}},
        {==}, (fields.put.m(a, rest, 2n+i, v, r), {==}))

def exps.split.m(+a: Nat, es: List<&2, Nt.Exp>) -> {Nat.add(Exps.only.m(a, es), Exps.refs.m(a, es)) == Exps.m(a, es) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      Equal.trans(Nat,
        Nat.add(Nat.add(Exp.need.m(a, e), Exps.only.m(a, rest)), Nat.add(Nat.add(Nat.mul(2n, a), Exp.ref.m(a, e)), Exps.refs.m(a, rest))),
        Nat.add(Exp.arg.m(a, e), Nat.add(Exps.only.m(a, rest), Exps.refs.m(a, rest))),
        Nat.add(Exp.arg.m(a, e), Exps.m(a, rest)),
        Li.lineq([a, Exp.need.m(a, e), Exps.only.m(a, rest), Exp.ref.m(a, e), Exps.refs.m(a, rest)],
          Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{3n}}, Li.Ex.v{4n}}},
          Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}, {==}),
        Equal.cong(Nat, Nat, z => Nat.add(Exp.arg.m(a, e), z), Nat.add(Exps.only.m(a, rest), Exps.refs.m(a, rest)), Exps.m(a, rest), exps.split.m(a, rest)))

def cell.fields.gen(+a: Nat, +es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out) ->
  Li.Le(Out.m(a, Cd.Exps.need(es, i, Cd.Fields.put(es, 0n, i, r))), Nat.add(Nat.add(Nat.mul(4n, a), Exps.m(a, es)), Out.m(a, r))):
  +f = Cd.Fields.put(es, 0n, i, r)
  %exps.split.m(a, es) : Li.Le(Out.m(a, Cd.Exps.need(es, i, f)), Nat.add(Nat.add(Nat.mul(4n, a), _), Out.m(a, r)))
  Li.lin([a, Out.m(a, Cd.Exps.need(es, i, f)), Out.m(a, f), Exps.only.m(a, es), Exps.refs.m(a, es), Out.m(a, r)],
    [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}},
     Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{4n}}, Li.Ex.v{5n}}}],
    Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Ex.v{5n}},
    {==}, (exps.need.m(a, es, i, f), (fields.put.m(a, es, 0n, i, r), {==})))

def cell.fields.two(+a: Nat, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out) ->
  Li.Le(Out.m(a, Cd.Exp.need(x, True{}, i, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, i), Cd.Exp.next(x, True{}, i),
    Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, i), Cd.Exp.next(x, True{}, i)), 0n, r)))),
    Nat.add(Nat.add(Nat.mul(4n, a), Exps.m(a, [x, y])), Out.m(a, r))):
  Li.lin([a, Out.m(a, Cd.Args.two(Ma.Op.cell_two{}, x, y, 0n, i, r)), Exp.arg.m(a, x), Exp.arg.m(a, y), Out.m(a, r)],
    [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}],
    Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{0n}}}}, Li.Ex.v{4n}},
    {==}, (args.two.m(a, Ma.Op.cell_two{}, x, y, 0n, i, r), {==}))

def cell.fields.q0(+a: Nat, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out) ->
  Li.Le(Out.m(a, Cd.Exp.need(x, False{}, i, Cd.Exp.need(y, True{}, Cd.Exp.next(x, False{}, i),
    Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, Cd.Exp.next(x, False{}, i)), Cd.Ref.any{}, 1n,
      Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r))))),
    Nat.add(Nat.add(Nat.mul(4n, a), Exps.m(a, [x, y])), Out.m(a, r))):
  +u = Cd.Exp.next(x, False{}, i)
  +p1 = Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r)
  +p2 = Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, p1)
  +q = Cd.Exp.need(y, True{}, u, p2)
  +hp1 : Li.Le(Out.m(a, p1), Nat.add(Nat.add(Nat.mul(4n, a), Exp.ref.m(a, x)), Out.m(a, r))) =
    %Equal.sym(Nat, Out.m(a, p1), Nat.add(Nat.add(Nat.mul(4n, a), Ref.m(a, Cd.Exp.ref(x, False{}, i))), Out.m(a, r)), put.m(a, Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r)) : Li.Le(_, Nat.add(Nat.add(Nat.mul(4n, a), Exp.ref.m(a, x)), Out.m(a, r)))
    %Equal.sym(Nat, Ref.m(a, Cd.Exp.ref(x, False{}, i)), Exp.ref.m(a, x), exp.ref.m(a, x, False{}, i)) : Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), _), Out.m(a, r)), Nat.add(Nat.add(Nat.mul(4n, a), Exp.ref.m(a, x)), Out.m(a, r)))
    K.le.refl(Nat.add(Nat.add(Nat.mul(4n, a), Exp.ref.m(a, x)), Out.m(a, r)))
  +hp2 : Li.Le(Out.m(a, p2), Nat.add(Nat.add(Nat.mul(4n, a), Exp.ref.m(a, y)), Out.m(a, p1))) =
    %Equal.sym(Nat, Out.m(a, p2), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, Cd.Exp.ref(y, True{}, u)), 0n)), Out.m(a, p1)), put.m(a, Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, p1)) : Li.Le(_, Nat.add(Nat.add(Nat.mul(4n, a), Exp.ref.m(a, y)), Out.m(a, p1)))
    %Equal.sym(Nat, Ref.m(a, Cd.Exp.ref(y, True{}, u)), Exp.ref.m(a, y), exp.ref.m(a, y, True{}, u)) : Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(_, 0n)), Out.m(a, p1)), Nat.add(Nat.add(Nat.mul(4n, a), Exp.ref.m(a, y)), Out.m(a, p1)))
    Li.lin([a, Exp.ref.m(a, y), Out.m(a, p1)], Nil{},
      Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Ex.v{2n}},
      Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, {==}, {==})
  Li.lin([a, Out.m(a, Cd.Exp.need(x, False{}, i, q)), Out.m(a, q), Out.m(a, p2), Out.m(a, p1), Exp.need.m(a, x), Exp.ref.m(a, x), Exp.need.m(a, y), Exp.ref.m(a, y), Out.m(a, r)],
    [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}},
     Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{3n}}},
     Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{8n}}, Li.Ex.v{4n}}},
     Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{6n}}, Li.Ex.v{9n}}}],
    Li.Ex.v{1n},
    Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{8n}}}, Li.Ex.k{0n}}}}, Li.Ex.v{9n}},
    {==}, (exp.need.m(a, x, False{}, i, q), (exp.need.m(a, y, True{}, u, p2), (hp2, (hp1, {==})))))

def cell.fields.m(+a: Nat, ty: Nt.Cell, es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out) ->
  Li.Le(Out.m(a, Cd.Cell.fields(ty, es, i, r)), Nat.add(Nat.add(Nat.mul(4n, a), Exps.m(a, es)), Out.m(a, r))):
  match ty es:
    case Nt.Cell.pair{Bk.Quan.Q0{}} Con{+x, Con{+y, Nil{}}}:
      cell.fields.q0(a, x, y, i, r)
    case Nt.Cell.pair{Bk.Quan.Q0{}} Nil{}:
      cell.fields.gen(a, Nil{}, i, r)
    case Nt.Cell.pair{Bk.Quan.Q0{}} Con{+x, Nil{}}:
      cell.fields.gen(a, [x], i, r)
    case Nt.Cell.pair{Bk.Quan.Q0{}} Con{+x, Con{+y, Con{+z, +rest}}}:
      cell.fields.gen(a, Con{x, Con{y, Con{z, rest}}}, i, r)
    case Nt.Cell.pair{Bk.Quan.Q1{}} Con{+x, Con{+y, Nil{}}}:
      cell.fields.two(a, x, y, i, r)
    case Nt.Cell.pair{Bk.Quan.Q1{}} Nil{}:
      cell.fields.gen(a, Nil{}, i, r)
    case Nt.Cell.pair{Bk.Quan.Q1{}} Con{+x, Nil{}}:
      cell.fields.gen(a, [x], i, r)
    case Nt.Cell.pair{Bk.Quan.Q1{}} Con{+x, Con{+y, Con{+z, +rest}}}:
      cell.fields.gen(a, Con{x, Con{y, Con{z, rest}}}, i, r)
    case Nt.Cell.pair{Bk.Quan.Q2{}} Con{+x, Con{+y, Nil{}}}:
      cell.fields.two(a, x, y, i, r)
    case Nt.Cell.pair{Bk.Quan.Q2{}} Nil{}:
      cell.fields.gen(a, Nil{}, i, r)
    case Nt.Cell.pair{Bk.Quan.Q2{}} Con{+x, Nil{}}:
      cell.fields.gen(a, [x], i, r)
    case Nt.Cell.pair{Bk.Quan.Q2{}} Con{+x, Con{+y, Con{+z, +rest}}}:
      cell.fields.gen(a, Con{x, Con{y, Con{z, rest}}}, i, r)
    case Nt.Cell.ctor{_, _} Con{+x, Con{+y, Nil{}}}:
      cell.fields.two(a, x, y, i, r)
    case Nt.Cell.ctor{_, _} Nil{}:
      cell.fields.gen(a, Nil{}, i, r)
    case Nt.Cell.ctor{_, _} Con{+x, Nil{}}:
      cell.fields.gen(a, [x], i, r)
    case Nt.Cell.ctor{_, _} Con{+x, Con{+y, Con{+z, +rest}}}:
      cell.fields.gen(a, Con{x, Con{y, Con{z, rest}}}, i, r)
    case Nt.Cell.fun{} Con{+x, Con{+y, Nil{}}}:
      cell.fields.two(a, x, y, i, r)
    case Nt.Cell.fun{} Nil{}:
      cell.fields.gen(a, Nil{}, i, r)
    case Nt.Cell.fun{} Con{+x, Nil{}}:
      cell.fields.gen(a, [x], i, r)
    case Nt.Cell.fun{} Con{+x, Con{+y, Con{+z, +rest}}}:
      cell.fields.gen(a, Con{x, Con{y, Con{z, rest}}}, i, r)
    case Nt.Cell.exp{} Con{+x, Con{+y, Nil{}}}:
      cell.fields.two(a, x, y, i, r)
    case Nt.Cell.exp{} Nil{}:
      cell.fields.gen(a, Nil{}, i, r)
    case Nt.Cell.exp{} Con{+x, Nil{}}:
      cell.fields.gen(a, [x], i, r)
    case Nt.Cell.exp{} Con{+x, Con{+y, Con{+z, +rest}}}:
      cell.fields.gen(a, Con{x, Con{y, Con{z, rest}}}, i, r)
    case Nt.Cell.con{} Con{+x, Con{+y, Nil{}}}:
      cell.fields.two(a, x, y, i, r)
    case Nt.Cell.con{} Nil{}:
      cell.fields.gen(a, Nil{}, i, r)
    case Nt.Cell.con{} Con{+x, Nil{}}:
      cell.fields.gen(a, [x], i, r)
    case Nt.Cell.con{} Con{+x, Con{+y, Con{+z, +rest}}}:
      cell.fields.gen(a, Con{x, Con{y, Con{z, rest}}}, i, r)
    case Nt.Cell.frame{} Con{+x, Con{+y, Nil{}}}:
      cell.fields.two(a, x, y, i, r)
    case Nt.Cell.frame{} Nil{}:
      cell.fields.gen(a, Nil{}, i, r)
    case Nt.Cell.frame{} Con{+x, Nil{}}:
      cell.fields.gen(a, [x], i, r)
    case Nt.Cell.frame{} Con{+x, Con{+y, Con{+z, +rest}}}:
      cell.fields.gen(a, Con{x, Con{y, Con{z, rest}}}, i, r)

def cell.put.m(+a: Nat, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +n: Nat, +r: Cd.Out) ->
  Li.Le(Out.m(a, Cd.Cell.put(t, es, n, r)), Nat.add(Nat.add(Nat.mul(11n, a), Nat.add(Cell.m(a, t), Exps.m(a, es))), Out.m(a, r))):
  +g = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(t), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(t, False{}, True{})}, n, r)
  +hg : Li.Le(Out.m(a, g), Nat.add(Nat.add(Nat.mul(7n, a), Cell.m(a, t)), Out.m(a, r))) =
    %Equal.sym(Nat, Out.m(a, g), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Nat.add(a, a), Nat.add(a, W32.m(a, Cd.Ptr.high(t, False{}, True{}))))), Out.m(a, r)),
      give.m(a, Ma.Op.new{}, Cd.Const(Cd.Cell.asks(t), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(t, False{}, True{})}, n, r)) :
      Li.Le(_, Nat.add(Nat.add(Nat.mul(7n, a), Cell.m(a, t)), Out.m(a, r)))
    %Equal.sym(Nat, W32.m(a, Cd.Ptr.high(t, False{}, True{})), Cell.m(a, t), ptr.high.m(a, t, False{}, True{})) :
      Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Nat.add(a, a), Nat.add(a, _))), Out.m(a, r)), Nat.add(Nat.add(Nat.mul(7n, a), Cell.m(a, t)), Out.m(a, r)))
    Li.lin([a, Cell.m(a, t), Out.m(a, r)], Nil{},
      Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}},
      Li.Ex.add{Li.Ex.add{Li.Ex.mul{7n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, {==}, {==})
  Li.lin([a, Out.m(a, Cd.Cell.fields(t, es, n, g)), Out.m(a, g), Cell.m(a, t), Exps.m(a, es), Out.m(a, r)],
    [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{4n}}, Li.Ex.v{2n}}},
     Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{7n, Li.Ex.v{0n}}, Li.Ex.v{3n}}, Li.Ex.v{5n}}}],
    Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{11n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Ex.v{5n}},
    {==}, (cell.fields.m(a, t, es, n, g), (hg, {==})))

def ins.code.m(+a: Nat, c: Nt.Ins, +n: Nat, +r: Cd.Out) ->
  Li.Le(Out.m(a, Cd.Ins.code(c, n, r)), Nat.add(Ins.m(a, c), Out.m(a, r))):
  match c:
    case Nt.Ins.let{+e, +d}:
      +q = Cd.Ins.code(d, 1n+n, r)
      Li.lin([Out.m(a, Cd.Exp.put(e, n, n, q)), Out.m(a, q), Exp.m(a, e), Ins.m(a, d), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}, {==}, (exp.put.m(a, e, n, n, q), (ins.code.m(a, d, 1n+n, r), {==})))
    case Nt.Ins.if{+o, +x, +y, +a0, +b0}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +m = Cd.Ins.code(b0, n, r)
      +h = Cd.Ins.code(a0, n, m)
      +q = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
      +p = Cd.Exp.need(y, ok, u, q)
      +tc = Nat.mul(Test.c(o), a)
      +ht : Li.Le(Steps.m(a, Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u))),
              Nat.add(tc, Nat.add(Test.labs(o), Nat.add(Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, x)), Exp.ref.m(a, y))))) =
        %exp.ref.m(a, x, True{}, n) : Li.Le(Steps.m(a, Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u))), Nat.add(tc, Nat.add(Test.labs(o), Nat.add(Nat.add(_, _), Exp.ref.m(a, y)))))
        %exp.ref.m(a, y, ok, u) : Li.Le(Steps.m(a, Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u))), Nat.add(tc, Nat.add(Test.labs(o), Nat.add(Nat.add(Ref.m(a, Cd.Exp.ref(x, True{}, n)), Ref.m(a, Cd.Exp.ref(x, True{}, n))), _))))
        test.steps.m(a, o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u))
      +hq : Li.Le(Out.m(a, q), Nat.add(tc, Nat.add(Test.labs(o), Nat.add(Nat.add(Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, x)), Exp.ref.m(a, y)), Nat.add(Ins.m(a, a0), Nat.add(Ins.m(a, b0), Out.m(a, r))))))) =
        %Equal.sym(Nat, Out.m(a, q), Nat.add(Steps.m(a, Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u))), Out.m(a, h)),
          steps.put.m(a, Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)) :
          Li.Le(_, Nat.add(tc, Nat.add(Test.labs(o), Nat.add(Nat.add(Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, x)), Exp.ref.m(a, y)), Nat.add(Ins.m(a, a0), Nat.add(Ins.m(a, b0), Out.m(a, r)))))))
        Li.lin([tc, Steps.m(a, Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u))), Out.m(a, h), Out.m(a, m), Test.labs(o), Exp.ref.m(a, x), Exp.ref.m(a, y), Ins.m(a, a0), Ins.m(a, b0), Out.m(a, r)],
          [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{5n}}, Li.Ex.v{6n}}}}},
           Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{3n}}},
           Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{9n}}}],
          Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}},
          Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{5n}}, Li.Ex.v{6n}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{9n}}}}}},
          {==}, (ht, (ins.code.m(a, a0, n, m), (ins.code.m(a, b0, n, r), {==}))))
      Li.lin([tc, Out.m(a, Cd.Exp.need(x, True{}, n, p)), Out.m(a, p), Out.m(a, q), Test.labs(o), Exp.ref.m(a, x), Exp.ref.m(a, y), Exp.need.m(a, x), Exp.need.m(a, y), Ins.m(a, a0), Ins.m(a, b0), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{3n}}},
         Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{5n}}, Li.Ex.v{6n}}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.add{Li.Ex.v{10n}, Li.Ex.v{11n}}}}}}}],
        Li.Ex.v{1n},
        Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{5n}}, Li.Ex.v{6n}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.v{10n}}}}}}}, Li.Ex.v{11n}},
        {==}, (exp.need.m(a, x, True{}, n, p), (exp.need.m(a, y, ok, u, q), (hq, {==}))))
    case Nt.Ins.cell{+t, +es, +d}:
      +q = Cd.Ins.code(d, 1n+n, r)
      Li.lin([a, Out.m(a, Cd.Cell.put(t, es, n, q)), Out.m(a, q), Cell.m(a, t), Exps.m(a, es), Ins.m(a, d), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{11n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}],
        Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{11n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}, Li.Ex.v{6n}},
        {==}, (cell.put.m(a, t, es, n, q), (ins.code.m(a, d, 1n+n, r), {==})))
    case Nt.Ins.call{+f, +es, +d}:
      +q = Cd.Ins.code(d, 1n+n, r)
      Li.lin([a, Out.m(a, Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{f}}, Cd.Word32.k{0}}, n, 0n, n, q)), Out.m(a, q), Exps.m(a, es), Ins.m(a, d), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.v{3n}}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}],
        Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Ex.v{5n}},
        {==}, (call.put.m(a, es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{f}}, Cd.Word32.k{0}}, n, 0n, n, q, {==}), (ins.code.m(a, d, 1n+n, r), {==})))
    case Nt.Ins.fix{+o, +x, +y, +a0, +f, +es, +d}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +q = Cd.Ins.code(d, 1n+n, r)
      +pr = Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q)
      +pt = Cd.Test(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q), pr)
      +m = Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{f}}, Cd.Word32.k{0}}, n, 0n, n, pt)
      +gm = Cd.Go(Cd.Out.count(q), m)
      +h = Cd.Exp.put(a0, n, n, gm)
      +sq = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
      +sp = Cd.Exp.need(y, ok, u, sq)
      +tc = Nat.mul(Test.c(o), a)
      +hpt : Li.Le(Out.m(a, pt), Nat.add(Nat.mul(12n, a), Out.m(a, q))) =
        %Equal.sym(Nat, Out.m(a, pt), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(a, a)), Out.m(a, pr)), test.m(a, Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q), pr)) : Li.Le(_, Nat.add(Nat.mul(12n, a), Out.m(a, q)))
        %Equal.sym(Nat, Out.m(a, pr), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Nat.add(a, a), 0n)), Out.m(a, q)), put.m(a, Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q)) : Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(a, a)), _), Nat.add(Nat.mul(12n, a), Out.m(a, q)))
        Li.lin([a, Out.m(a, q)], Nil{},
          Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.k{0n}}}, Li.Ex.v{1n}}},
          Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==}, {==})
      +hgm : Li.Le(Out.m(a, gm), Nat.add(Nat.mul(22n, a), Nat.add(Exps.m(a, es), Nat.add(Ins.m(a, d), Out.m(a, r))))) =
        %Equal.sym(Nat, Out.m(a, gm), Nat.add(Nat.mul(4n, a), Out.m(a, m)), go.m(a, Cd.Out.count(q), m)) : Li.Le(_, Nat.add(Nat.mul(22n, a), Nat.add(Exps.m(a, es), Nat.add(Ins.m(a, d), Out.m(a, r)))))
        Li.lin([a, Out.m(a, m), Out.m(a, pt), Out.m(a, q), Exps.m(a, es), Ins.m(a, d), Out.m(a, r)],
          [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.v{4n}}, Li.Ex.v{2n}}},
           Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{0n}}, Li.Ex.v{3n}}},
           Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}],
          Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}},
          Li.Ex.add{Li.Ex.mul{22n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}},
          {==}, (call.put.m(a, es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{f}}, Cd.Word32.k{0}}, n, 0n, n, pt, {==}), (hpt, (ins.code.m(a, d, 1n+n, r), {==}))))
      +ht : Li.Le(Steps.m(a, Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u))),
              Nat.add(tc, Nat.add(Test.labs(o), Nat.add(Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, x)), Exp.ref.m(a, y))))) =
        %exp.ref.m(a, x, True{}, n) : Li.Le(Steps.m(a, Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u))), Nat.add(tc, Nat.add(Test.labs(o), Nat.add(Nat.add(_, _), Exp.ref.m(a, y)))))
        %exp.ref.m(a, y, ok, u) : Li.Le(Steps.m(a, Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u))), Nat.add(tc, Nat.add(Test.labs(o), Nat.add(Nat.add(Ref.m(a, Cd.Exp.ref(x, True{}, n)), Ref.m(a, Cd.Exp.ref(x, True{}, n))), _))))
        test.steps.m(a, o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u))
      +hsq : Li.Le(Out.m(a, sq), Nat.add(Nat.mul(22n, a), Nat.add(tc, Nat.add(Test.labs(o), Nat.add(Nat.add(Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, x)), Exp.ref.m(a, y)), Nat.add(Exp.m(a, a0), Nat.add(Exps.m(a, es), Nat.add(Ins.m(a, d), Out.m(a, r))))))))) =
        %Equal.sym(Nat, Out.m(a, sq), Nat.add(Steps.m(a, Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u))), Out.m(a, h)),
          steps.put.m(a, Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)) :
          Li.Le(_, Nat.add(Nat.mul(22n, a), Nat.add(tc, Nat.add(Test.labs(o), Nat.add(Nat.add(Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, x)), Exp.ref.m(a, y)), Nat.add(Exp.m(a, a0), Nat.add(Exps.m(a, es), Nat.add(Ins.m(a, d), Out.m(a, r)))))))))
        Li.lin([a, tc, Steps.m(a, Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u))), Out.m(a, h), Out.m(a, gm), Test.labs(o), Exp.ref.m(a, x), Exp.ref.m(a, y), Exp.m(a, a0), Exps.m(a, es), Ins.m(a, d), Out.m(a, r)],
          [Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{6n}}, Li.Ex.v{7n}}}}},
           Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{4n}}},
           Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.add{Li.Ex.mul{22n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.add{Li.Ex.v{10n}, Li.Ex.v{11n}}}}}],
          Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}},
          Li.Ex.add{Li.Ex.mul{22n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{6n}}, Li.Ex.v{7n}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.add{Li.Ex.v{10n}, Li.Ex.v{11n}}}}}}}},
          {==}, (ht, (exp.put.m(a, a0, n, n, gm), (hgm, {==}))))
      Li.lin([a, tc, Out.m(a, Cd.Exp.need(x, True{}, n, sp)), Out.m(a, sp), Out.m(a, sq), Test.labs(o), Exp.ref.m(a, x), Exp.ref.m(a, y), Exp.need.m(a, x), Exp.need.m(a, y), Exp.m(a, a0), Exps.m(a, es), Ins.m(a, d), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{3n}}},
         Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.v{4n}}},
         Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.add{Li.Ex.mul{22n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{6n}}, Li.Ex.v{7n}}, Li.Ex.add{Li.Ex.v{10n}, Li.Ex.add{Li.Ex.v{11n}, Li.Ex.add{Li.Ex.v{12n}, Li.Ex.v{13n}}}}}}}}}],
        Li.Ex.v{2n},
        Li.Ex.add{Li.Ex.add{Li.Ex.mul{22n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{6n}}, Li.Ex.v{7n}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.add{Li.Ex.v{10n}, Li.Ex.add{Li.Ex.v{11n}, Li.Ex.v{12n}}}}}}}}}, Li.Ex.v{13n}},
        {==}, (exp.need.m(a, x, True{}, n, sp), (exp.need.m(a, y, ok, u, sq), (hsq, {==}))))
    case Nt.Ins.store{+x, +i, +e, +d}:
      +u = Cd.Exp.next(x, False{}, n)
      +cd = Cd.Ins.code(d, n, r)
      +p = Cd.Put(Ma.Op.store{}, Cd.Exp.ref(x, False{}, n), Cd.Exp.ref(e, True{}, u), i, cd)
      +q = Cd.Exp.need(e, True{}, u, p)
      +hp : Li.Le(Out.m(a, p), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, e))), Out.m(a, cd))) =
        %Equal.sym(Nat, Out.m(a, p), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, Cd.Exp.ref(x, False{}, n)), Ref.m(a, Cd.Exp.ref(e, True{}, u)))), Out.m(a, cd)),
          put.m(a, Ma.Op.store{}, Cd.Exp.ref(x, False{}, n), Cd.Exp.ref(e, True{}, u), i, cd)) : Li.Le(_, Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, e))), Out.m(a, cd)))
        %Equal.sym(Nat, Ref.m(a, Cd.Exp.ref(x, False{}, n)), Exp.ref.m(a, x), exp.ref.m(a, x, False{}, n)) : Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(_, Ref.m(a, Cd.Exp.ref(e, True{}, u)))), Out.m(a, cd)), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, e))), Out.m(a, cd)))
        %Equal.sym(Nat, Ref.m(a, Cd.Exp.ref(e, True{}, u)), Exp.ref.m(a, e), exp.ref.m(a, e, True{}, u)) : Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), _)), Out.m(a, cd)), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, e))), Out.m(a, cd)))
        K.le.refl(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, e))), Out.m(a, cd)))
      Li.lin([a, Out.m(a, Cd.Exp.need(x, False{}, n, q)), Out.m(a, q), Out.m(a, p), Out.m(a, cd), Exp.need.m(a, x), Exp.ref.m(a, x), Exp.need.m(a, e), Exp.ref.m(a, e), Ins.m(a, d), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{3n}}},
         Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{8n}}}, Li.Ex.v{4n}}},
         Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.v{10n}}}],
        Li.Ex.v{1n},
        Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{8n}}}, Li.Ex.v{9n}}}, Li.Ex.v{10n}},
        {==}, (exp.need.m(a, x, False{}, n, q), (exp.need.m(a, e, True{}, u, p), (hp, (ins.code.m(a, d, n, r), {==})))))
    case Nt.Ins.set{+i, +e, +d}:
      +cd = Cd.Ins.code(d, n, r)
      +p = Cd.Reg.put(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, n), cd)
      +hp : Li.Le(Out.m(a, p), Nat.add(Nat.add(Nat.mul(4n, a), Exp.ref.m(a, e)), Out.m(a, cd))) =
        %Equal.sym(Nat, Out.m(a, p), Nat.add(Nat.add(Nat.mul(4n, a), Ref.m(a, Cd.Exp.ref(e, True{}, n))), Out.m(a, cd)), reg.put.m(a, U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, n), cd)) : Li.Le(_, Nat.add(Nat.add(Nat.mul(4n, a), Exp.ref.m(a, e)), Out.m(a, cd)))
        %Equal.sym(Nat, Ref.m(a, Cd.Exp.ref(e, True{}, n)), Exp.ref.m(a, e), exp.ref.m(a, e, True{}, n)) : Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), _), Out.m(a, cd)), Nat.add(Nat.add(Nat.mul(4n, a), Exp.ref.m(a, e)), Out.m(a, cd)))
        K.le.refl(Nat.add(Nat.add(Nat.mul(4n, a), Exp.ref.m(a, e)), Out.m(a, cd)))
      Li.lin([a, Out.m(a, Cd.Exp.need(e, True{}, n, p)), Out.m(a, p), Out.m(a, cd), Exp.need.m(a, e), Exp.ref.m(a, e), Ins.m(a, d), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{5n}}, Li.Ex.v{3n}}},
         Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}}],
        Li.Ex.v{1n},
        Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Ex.v{6n}}}, Li.Ex.v{7n}},
        {==}, (exp.need.m(a, e, True{}, n, p), (hp, (ins.code.m(a, d, n, r), {==}))))
    case Nt.Ins.put{+x, +y, +e, +d}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +cd = Cd.Ins.code(d, n, r)
      +p1 = Cd.Put(Ma.Op.put{}, Cd.Ref.local{n}, Cd.Exp.ref(e, True{}, 1n+n), 0n, cd)
      +p2 = Cd.Exp.need(e, True{}, 1n+n, p1)
      +p3 = Cd.Give(Ma.Op.add{}, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u), n, p2)
      +p4 = Cd.Exp.need(y, ok, u, p3)
      +hp1 : Li.Le(Out.m(a, p1), Nat.add(Nat.add(Nat.mul(4n, a), Exp.ref.m(a, e)), Out.m(a, cd))) =
        %Equal.sym(Nat, Out.m(a, p1), Nat.add(Nat.add(Nat.mul(4n, a), Ref.m(a, Cd.Exp.ref(e, True{}, 1n+n))), Out.m(a, cd)), put.m(a, Ma.Op.put{}, Cd.Ref.local{n}, Cd.Exp.ref(e, True{}, 1n+n), 0n, cd)) : Li.Le(_, Nat.add(Nat.add(Nat.mul(4n, a), Exp.ref.m(a, e)), Out.m(a, cd)))
        %Equal.sym(Nat, Ref.m(a, Cd.Exp.ref(e, True{}, 1n+n)), Exp.ref.m(a, e), exp.ref.m(a, e, True{}, 1n+n)) : Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), _), Out.m(a, cd)), Nat.add(Nat.add(Nat.mul(4n, a), Exp.ref.m(a, e)), Out.m(a, cd)))
        K.le.refl(Nat.add(Nat.add(Nat.mul(4n, a), Exp.ref.m(a, e)), Out.m(a, cd)))
      +hp3 : Li.Le(Out.m(a, p3), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, y))), Out.m(a, p2))) =
        %Equal.sym(Nat, Out.m(a, p3), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, Cd.Exp.ref(x, True{}, n)), Ref.m(a, Cd.Exp.ref(y, ok, u)))), Out.m(a, p2)), give.m(a, Ma.Op.add{}, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u), n, p2)) : Li.Le(_, Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, y))), Out.m(a, p2)))
        %Equal.sym(Nat, Ref.m(a, Cd.Exp.ref(x, True{}, n)), Exp.ref.m(a, x), exp.ref.m(a, x, True{}, n)) : Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(_, Ref.m(a, Cd.Exp.ref(y, ok, u)))), Out.m(a, p2)), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, y))), Out.m(a, p2)))
        %Equal.sym(Nat, Ref.m(a, Cd.Exp.ref(y, ok, u)), Exp.ref.m(a, y), exp.ref.m(a, y, ok, u)) : Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), _)), Out.m(a, p2)), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, y))), Out.m(a, p2)))
        K.le.refl(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, y))), Out.m(a, p2)))
      +hp2 : Li.Le(Out.m(a, p2), Nat.add(Nat.mul(2n, a), Nat.add(Exp.arg.m(a, e), Nat.add(Ins.m(a, d), Out.m(a, r))))) =
        Li.lin([a, Out.m(a, p2), Out.m(a, p1), Out.m(a, cd), Exp.need.m(a, e), Exp.ref.m(a, e), Ins.m(a, d), Out.m(a, r)],
          [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{2n}}},
           Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{5n}}, Li.Ex.v{3n}}},
           Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}}],
          Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}}},
          {==}, (exp.need.m(a, e, True{}, 1n+n, p1), (hp1, (ins.code.m(a, d, n, r), {==}))))
      Li.lin([a, Out.m(a, Cd.Exp.need(x, True{}, n, p4)), Out.m(a, p4), Out.m(a, p3), Out.m(a, p2), Exp.need.m(a, x), Exp.ref.m(a, x), Exp.need.m(a, y), Exp.ref.m(a, y), Exp.arg.m(a, e), Ins.m(a, d), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{3n}}},
         Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{8n}}}, Li.Ex.v{4n}}},
         Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.add{Li.Ex.v{10n}, Li.Ex.v{11n}}}}}],
        Li.Ex.v{1n},
        Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{8n}}}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.v{10n}}}}}, Li.Ex.v{11n}},
        {==}, (exp.need.m(a, x, True{}, n, p4), (exp.need.m(a, y, ok, u, p3), (hp3, (hp2, {==})))))
    case Nt.Ins.grow{+e, +d}:
      +cd = Cd.Ins.code(d, 1n+n, r)
      +g = Cd.Grow.put(1, Cd.Exp.ref(e, False{}, n), n, 1n+n, cd)
      +hg : Li.Le(Out.m(a, g), Nat.add(Nat.add(Nat.mul(56n, a), Nat.add(Exp.ref.m(a, e), Exp.ref.m(a, e))), Out.m(a, cd))) =
        %Equal.sym(Nat, Out.m(a, g), Nat.add(Nat.add(Nat.mul(56n, a), Nat.add(Ref.m(a, Cd.Exp.ref(e, False{}, n)), Ref.m(a, Cd.Exp.ref(e, False{}, n)))), Out.m(a, cd)), grow.put.m(a, 1, Cd.Exp.ref(e, False{}, n), n, 1n+n, cd)) : Li.Le(_, Nat.add(Nat.add(Nat.mul(56n, a), Nat.add(Exp.ref.m(a, e), Exp.ref.m(a, e))), Out.m(a, cd)))
        %Equal.sym(Nat, Ref.m(a, Cd.Exp.ref(e, False{}, n)), Exp.ref.m(a, e), exp.ref.m(a, e, False{}, n)) : Li.Le(Nat.add(Nat.add(Nat.mul(56n, a), Nat.add(_, _)), Out.m(a, cd)), Nat.add(Nat.add(Nat.mul(56n, a), Nat.add(Exp.ref.m(a, e), Exp.ref.m(a, e))), Out.m(a, cd)))
        K.le.refl(Nat.add(Nat.add(Nat.mul(56n, a), Nat.add(Exp.ref.m(a, e), Exp.ref.m(a, e))), Out.m(a, cd)))
      Li.lin([a, Out.m(a, Cd.Exp.need(e, False{}, n, g)), Out.m(a, g), Out.m(a, cd), Exp.need.m(a, e), Exp.ref.m(a, e), Ins.m(a, d), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{56n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{5n}}}, Li.Ex.v{3n}}},
         Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}}],
        Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{56n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{5n}}, Li.Ex.v{6n}}}}, Li.Ex.v{7n}},
        {==}, (exp.need.m(a, e, False{}, n, g), (hg, (ins.code.m(a, d, 1n+n, r), {==}))))
    case Nt.Ins.flat_get{+e, +d}:
      +cd = Cd.Ins.code(d, 1n+n, r)
      +p = Cd.Give(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, n, cd)
      +hp : Li.Le(Out.m(a, p), Nat.add(Nat.add(Nat.mul(4n, a), Exp.ref.m(a, e)), Out.m(a, cd))) =
        %Equal.sym(Nat, Out.m(a, p), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, Cd.Exp.ref(e, True{}, n)), 0n)), Out.m(a, cd)), give.m(a, Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, n, cd)) : Li.Le(_, Nat.add(Nat.add(Nat.mul(4n, a), Exp.ref.m(a, e)), Out.m(a, cd)))
        %Equal.sym(Nat, Ref.m(a, Cd.Exp.ref(e, True{}, n)), Exp.ref.m(a, e), exp.ref.m(a, e, True{}, n)) : Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(_, 0n)), Out.m(a, cd)), Nat.add(Nat.add(Nat.mul(4n, a), Exp.ref.m(a, e)), Out.m(a, cd)))
        Li.lin([a, Exp.ref.m(a, e), Out.m(a, cd)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, {==}, {==})
      Li.lin([a, Out.m(a, Cd.Exp.need(e, True{}, n, p)), Out.m(a, p), Out.m(a, cd), Exp.need.m(a, e), Exp.ref.m(a, e), Ins.m(a, d), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{5n}}, Li.Ex.v{3n}}},
         Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}}],
        Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Ex.v{6n}}}, Li.Ex.v{7n}},
        {==}, (exp.need.m(a, e, True{}, n, p), (hp, (ins.code.m(a, d, 1n+n, r), {==}))))
    case Nt.Ins.flat_set{+x, +e, +d}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +cd = Cd.Ins.code(d, n, r)
      +p = Cd.Put(Ma.Op.flat_set{}, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(e, ok, u), 0n, cd)
      +q = Cd.Exp.need(e, ok, u, p)
      +hp : Li.Le(Out.m(a, p), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, e))), Out.m(a, cd))) =
        %Equal.sym(Nat, Out.m(a, p), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, Cd.Exp.ref(x, True{}, n)), Ref.m(a, Cd.Exp.ref(e, ok, u)))), Out.m(a, cd)), put.m(a, Ma.Op.flat_set{}, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(e, ok, u), 0n, cd)) : Li.Le(_, Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, e))), Out.m(a, cd)))
        %Equal.sym(Nat, Ref.m(a, Cd.Exp.ref(x, True{}, n)), Exp.ref.m(a, x), exp.ref.m(a, x, True{}, n)) : Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(_, Ref.m(a, Cd.Exp.ref(e, ok, u)))), Out.m(a, cd)), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, e))), Out.m(a, cd)))
        %Equal.sym(Nat, Ref.m(a, Cd.Exp.ref(e, ok, u)), Exp.ref.m(a, e), exp.ref.m(a, e, ok, u)) : Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), _)), Out.m(a, cd)), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, e))), Out.m(a, cd)))
        K.le.refl(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Exp.ref.m(a, x), Exp.ref.m(a, e))), Out.m(a, cd)))
      Li.lin([a, Out.m(a, Cd.Exp.need(x, True{}, n, q)), Out.m(a, q), Out.m(a, p), Out.m(a, cd), Exp.need.m(a, x), Exp.ref.m(a, x), Exp.need.m(a, e), Exp.ref.m(a, e), Ins.m(a, d), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{3n}}},
         Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{8n}}}, Li.Ex.v{4n}}},
         Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.v{10n}}}],
        Li.Ex.v{1n},
        Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{8n}}}, Li.Ex.v{9n}}}, Li.Ex.v{10n}},
        {==}, (exp.need.m(a, x, True{}, n, q), (exp.need.m(a, e, ok, u, p), (hp, (ins.code.m(a, d, n, r), {==})))))
    case Nt.Ins.flat_grow{+e, +d}:
      +cd = Cd.Ins.code(d, 1n+n, r)
      +g = Cd.Grow.put(2, Cd.Exp.ref(e, False{}, n), n, 1n+n, cd)
      +hg : Li.Le(Out.m(a, g), Nat.add(Nat.add(Nat.mul(56n, a), Nat.add(Exp.ref.m(a, e), Exp.ref.m(a, e))), Out.m(a, cd))) =
        %Equal.sym(Nat, Out.m(a, g), Nat.add(Nat.add(Nat.mul(56n, a), Nat.add(Ref.m(a, Cd.Exp.ref(e, False{}, n)), Ref.m(a, Cd.Exp.ref(e, False{}, n)))), Out.m(a, cd)), grow.put.m(a, 2, Cd.Exp.ref(e, False{}, n), n, 1n+n, cd)) : Li.Le(_, Nat.add(Nat.add(Nat.mul(56n, a), Nat.add(Exp.ref.m(a, e), Exp.ref.m(a, e))), Out.m(a, cd)))
        %Equal.sym(Nat, Ref.m(a, Cd.Exp.ref(e, False{}, n)), Exp.ref.m(a, e), exp.ref.m(a, e, False{}, n)) : Li.Le(Nat.add(Nat.add(Nat.mul(56n, a), Nat.add(_, _)), Out.m(a, cd)), Nat.add(Nat.add(Nat.mul(56n, a), Nat.add(Exp.ref.m(a, e), Exp.ref.m(a, e))), Out.m(a, cd)))
        K.le.refl(Nat.add(Nat.add(Nat.mul(56n, a), Nat.add(Exp.ref.m(a, e), Exp.ref.m(a, e))), Out.m(a, cd)))
      Li.lin([a, Out.m(a, Cd.Exp.need(e, False{}, n, g)), Out.m(a, g), Out.m(a, cd), Exp.need.m(a, e), Exp.ref.m(a, e), Ins.m(a, d), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{56n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{5n}}}, Li.Ex.v{3n}}},
         Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}}],
        Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{56n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{5n}}, Li.Ex.v{6n}}}}, Li.Ex.v{7n}},
        {==}, (exp.need.m(a, e, False{}, n, g), (hg, (ins.code.m(a, d, 1n+n, r), {==}))))
    case Nt.Ins.jump{+f, +es}:
      jump.put.m(a, es, Cd.Word32.fn{f}, 0n, n, r, {==})
    case Nt.Ins.goto{+e, +es}:
      goto.put.m(a, es, e, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Exp, es))}, 0n, n, r, {==})
    case Nt.Ins.ret{+e}:
      +p = Cd.Put(Ma.Op.return{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0n, r)
      +hp : Li.Le(Out.m(a, p), Nat.add(Nat.add(Nat.mul(4n, a), Exp.ref.m(a, e)), Out.m(a, r))) =
        %Equal.sym(Nat, Out.m(a, p), Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(Ref.m(a, Cd.Exp.ref(e, True{}, n)), 0n)), Out.m(a, r)), put.m(a, Ma.Op.return{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0n, r)) : Li.Le(_, Nat.add(Nat.add(Nat.mul(4n, a), Exp.ref.m(a, e)), Out.m(a, r)))
        %Equal.sym(Nat, Ref.m(a, Cd.Exp.ref(e, True{}, n)), Exp.ref.m(a, e), exp.ref.m(a, e, True{}, n)) : Li.Le(Nat.add(Nat.add(Nat.mul(4n, a), Nat.add(_, 0n)), Out.m(a, r)), Nat.add(Nat.add(Nat.mul(4n, a), Exp.ref.m(a, e)), Out.m(a, r)))
        Li.lin([a, Exp.ref.m(a, e), Out.m(a, r)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, {==}, {==})
      Li.lin([a, Out.m(a, Cd.Exp.need(e, True{}, n, p)), Out.m(a, p), Exp.need.m(a, e), Exp.ref.m(a, e), Out.m(a, r)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{4n}}, Li.Ex.v{5n}}}],
        Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, Li.Ex.v{5n}},
        {==}, (exp.need.m(a, e, True{}, n, p), (hp, {==})))
    case Nt.Ins.trap{}:
      %Equal.sym(Nat, Out.m(a, Cd.Host.put(6, Cd.Ref.any{}, Cd.Ref.any{}, r)), Nat.add(Nat.add(Nat.mul(4n, a), 0n), Out.m(a, r)),
        host.put.m(a, 6, Cd.Ref.any{}, Cd.Ref.any{}, r)) : Li.Le(_, Nat.add(Nat.mul(4n, a), Out.m(a, r)))
      Li.lin([a, Out.m(a, r)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==}, {==})

# Function lists and runtime bounds
# ---------------------------------

def fun.m.le(+a: Nat, f: Nt.Fun) -> Li.Le(Body.m(a, Cd.Fun.body(f)), Fun.m(a, f)):
  match f:
    case Nt.Fun{+g, +n, +c}:
      +o = Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}})
      %Equal.sym(Nat, Body.m(a, Cd.Out.body(o, g, n)), Nat.add(a, Out.m(a, o)), out.body.m(a, o, g, n)) : Li.Le(_, Nat.add(a, Ins.m(a, c)))
      K.le.mono(a, Out.m(a, o), Ins.m(a, c),
        (%K.add.zero(Ins.m(a, c)) : Li.Le(Out.m(a, o), _); ins.code.m(a, c, n, Cd.Out{0, n, Nil{}})))

def funs.m.le(+a: Nat, fs: List<&2, Nt.Fun>) -> Li.Le(Bodies.m(a, Ls.Funs.bodies(fs, Nil{})), Funs.m(a, fs)):
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      %Equal.sym(Nat, Bodies.m(a, Con{Cd.Fun.body(f), Ls.Funs.bodies(rest, Nil{})}),
        Nat.add(Body.m(a, Cd.Fun.body(f)), Bodies.m(a, Ls.Funs.bodies(rest, Nil{}))),
        bodies.m.con(a, Cd.Fun.body(f), Ls.Funs.bodies(rest, Nil{}))) : Li.Le(_, Nat.add(Fun.m(a, f), Funs.m(a, rest)))
      Li.lin([Body.m(a, Cd.Fun.body(f)), Bodies.m(a, Ls.Funs.bodies(rest, Nil{})), Fun.m(a, f), Funs.m(a, rest)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{3n}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, {==},
        (fun.m.le(a, f), (funs.m.le(a, rest), {==})))

def fun.w.le(+f: Nt.Fun) -> Li.Le(Body.len(Cd.Fun.body(f)), Fun.w(f)):
  %body.m.one(Cd.Fun.body(f)) : Li.Le(_, Fun.w(f))
  fun.m.le(1n, f)

def funs.w.le(+fs: List<&2, Nt.Fun>) -> Li.Le(Bodies.len(Ls.Funs.bodies(fs, Nil{})), Funs.w(fs)):
  %bodies.m.one(Ls.Funs.bodies(fs, Nil{})) : Li.Le(_, Funs.w(fs))
  funs.m.le(1n, fs)

def rt.len.bound(+y: Rt.Layout) -> Li.Le(Funs.w(Rt.Runtime.funs.of(y)), 50000n):
  {==}

def rt.len.le(+y: Rt.Layout) -> Li.Le(Bodies.len(Ls.Funs.bodies(Rt.Runtime.funs.of(y), Nil{})), 50000n):
  K.le.trans(Bodies.len(Ls.Funs.bodies(Rt.Runtime.funs.of(y), Nil{})), Funs.w(Rt.Runtime.funs.of(y)), 50000n,
    funs.w.le(Rt.Runtime.funs.of(y)), rt.len.bound(y))
