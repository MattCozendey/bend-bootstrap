# SPIR-V Build: linear O(size) label-count bound for runtime functions
# =====================================================================
#
# Proves Nat.is_le(Bodies.labs(Ls.Funs.bodies(fs, Nil{})), Funs.labs(fs)) == True{}
# structurally on Nt.Exp / Nt.Ins without expanding Cd.Ins.code's duplicated branch
# continuations, and derives rt.labs.le(y) in milliseconds by {==} on Funs.labs.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Naive/proofs/lin.bend as Li
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../Machine/impl.bend as Ma
import ../../Code/impl.bend as Cd
import ../../Link/spec.bend as Ls

# Raw label-occurrence counts on SPIR-V Code
# ------------------------------------------

def W32.labs(w: Cd.Word32) -> Nat:
  match w:
    case Cd.Word32.label{_}:
      1n
    case Cd.Word32.high{_, _}:
      1n
    case _:
      0n

def Ws.labs(ws: List<&2, Cd.Word32>) -> Nat:
  match ws:
    case Nil{}:
      0n
    case Con{w, rest}:
      Nat.add(W32.labs(w), Ws.labs(rest))

def Bodies.labs(bs: List<&2, Cd.Body>) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{Cd.Body{_, _, _, ws}, rest}:
      Nat.add(Ws.labs(ws), Bodies.labs(rest))

def Body.labs(b: Cd.Body) -> Nat:
  match b:
    case Cd.Body{_, _, _, ws}:
      Ws.labs(ws)

def Ref.labs(r: Cd.Ref) -> Nat:
  match r:
    case Cd.Ref.const{lo, hi}:
      Nat.add(W32.labs(lo), W32.labs(hi))
    case _:
      0n

def Mode.labs(m: Cd.Mode) -> Nat:
  match m:
    case Cd.Mode{_, _, _, ks}:
      Ws.labs(ks)

def Instr.labs(i: Cd.Instr) -> Nat:
  match i:
    case Cd.Instr{_, x, y, _, d}:
      Nat.add(W32.labs(d), Nat.add(Ref.labs(x), Ref.labs(y)))

def Instrs.labs(ins: List<&2, Cd.Instr>) -> Nat:
  match ins:
    case Nil{}:
      0n
    case Con{i, rest}:
      Nat.add(Instr.labs(i), Instrs.labs(rest))

def Out.labs(o: Cd.Out) -> Nat:
  match o:
    case Cd.Out{_, _, xs}:
      Instrs.labs(xs)

def Step.labs(st: Cd.Step) -> Nat:
  match st:
    case Cd.Step.need{_, x, y}:
      Nat.add(Ref.labs(x), Ref.labs(y))
    case Cd.Step.hit{_, x, y}:
      Nat.add(Ref.labs(x), Ref.labs(y))

def Steps.labs(ss: List<&2, Cd.Step>) -> Nat:
  match ss:
    case Nil{}:
      0n
    case Con{st, rest}:
      Nat.add(Step.labs(st), Steps.labs(rest))

def Calc.labs(c: Cd.Calc) -> Nat:
  match c:
    case Cd.Calc{_, x, y}:
      Nat.add(Ref.labs(x), Ref.labs(y))
    case Cd.Calc.two{_, x, y, _, z}:
      Nat.add(Ref.labs(x), Nat.add(Ref.labs(y), Ref.labs(z)))

# Exact label counts from Body down to Out
# ----------------------------------------

def bodies.labs.con(b: Cd.Body, +rest: List<&2, Cd.Body>) ->
  {Bodies.labs(Con{b, rest}) == Nat.add(Body.labs(b), Bodies.labs(rest)) : Nat}:
  match b:
    case Cd.Body{_, _, _, _}:
      {==}

def ws.labs.app(a: List<&2, Cd.Word32>, +b: List<&2, Cd.Word32>) ->
  {Ws.labs(List.append(&2, Cd.Word32, a, b)) == Nat.add(Ws.labs(a), Ws.labs(b)) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{+w, +rest}:
      Equal.trans(Nat,
        Nat.add(W32.labs(w), Ws.labs(List.append(&2, Cd.Word32, rest, b))),
        Nat.add(W32.labs(w), Nat.add(Ws.labs(rest), Ws.labs(b))),
        Nat.add(Nat.add(W32.labs(w), Ws.labs(rest)), Ws.labs(b)),
        Equal.cong(Nat, Nat, z => Nat.add(W32.labs(w), z),
          Ws.labs(List.append(&2, Cd.Word32, rest, b)), Nat.add(Ws.labs(rest), Ws.labs(b)), ws.labs.app(rest, b)),
        Equal.sym(Nat, Nat.add(Nat.add(W32.labs(w), Ws.labs(rest)), Ws.labs(b)),
          Nat.add(W32.labs(w), Nat.add(Ws.labs(rest), Ws.labs(b))), K.add.assoc(W32.labs(w), Ws.labs(rest), Ws.labs(b))))

def ws.labs.rev(a: List<&2, Cd.Word32>, +acc: List<&2, Cd.Word32>) ->
  {Ws.labs(List.reverse.go(&2, Cd.Word32, a, acc)) == Nat.add(Ws.labs(a), Ws.labs(acc)) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{+w, +rest}:
      Equal.trans(Nat,
        Ws.labs(List.reverse.go(&2, Cd.Word32, rest, Con{w, acc})),
        Nat.add(Ws.labs(rest), Nat.add(W32.labs(w), Ws.labs(acc))),
        Nat.add(Nat.add(W32.labs(w), Ws.labs(rest)), Ws.labs(acc)),
        ws.labs.rev(rest, Con{w, acc}),
        Li.lineq([W32.labs(w), Ws.labs(rest), Ws.labs(acc)],
          Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}},
          Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, {==}))

def ref.mode.labs(r: Cd.Ref, +at: U32) -> {Mode.labs(Cd.Ref.mode(r, at)) == Ref.labs(r) : Nat}:
  match r:
    case Cd.Ref.local{_}:
      {==}
    case Cd.Ref.const{+lo, +hi}:
      Equal.cong(Nat, Nat, z => Nat.add(W32.labs(lo), z), Nat.add(W32.labs(hi), 0n), W32.labs(hi), K.add.zero(W32.labs(hi)))
    case Cd.Ref.cell{_, _}:
      {==}
    case Cd.Ref.reg{_}:
      {==}
    case Cd.Ref.any{}:
      {==}

def mode.words.labs(m: Cd.Mode, +r: List<&2, Cd.Word32>) ->
  {Ws.labs(Cd.Mode.words(m, r)) == Nat.add(Mode.labs(m), Ws.labs(r)) : Nat}:
  match m:
    case Cd.Mode{_, _, _, +ks}:
      ws.labs.app(ks, r)

def modes.instr.labs(x: Cd.Mode, y: Cd.Mode, +o: U32, +e: U32, +d: Cd.Word32, +r: List<&2, Cd.Word32>) ->
  {Ws.labs(Cd.Modes.instr(x, y, o, e, d, r)) == Nat.add(W32.labs(d), Ws.labs(r)) : Nat}:
  match x y:
    case Cd.Mode{_, _, _, _} Cd.Mode{_, _, _, _}:
      {==}

def instrs.words.labs(ins: List<&2, Cd.Instr>, +at: U32, +ks: List<&2, Cd.Word32>) ->
  {Ws.labs(Cd.Instrs.words(ins, at, ks)) == Nat.add(Instrs.labs(ins), Ws.labs(ks)) : Nat}:
  match ins:
    case Nil{}:
      Equal.trans(Nat, Ws.labs(List.reverse.go(&2, Cd.Word32, ks, Nil{})), Nat.add(Ws.labs(ks), 0n), Ws.labs(ks),
        ws.labs.rev(ks, Nil{}), K.add.zero(Ws.labs(ks)))
    case Con{Cd.Instr{+o, +x, +y, +e, +d}, +rest}:
      +m = Cd.Ref.mode(x, at)
      +a2 = U32.add(at, Cd.Mode.size(m))
      +l = Cd.Ref.mode(y, a2)
      +mw = Cd.Mode.words(m, Cd.Mode.words(l, Nil{}))
      +ks2 = List.reverse.go(&2, Cd.Word32, mw, ks)
      +at2 = U32.sub(U32.add(a2, Cd.Mode.size(l)), 4)
      +emw : {Ws.labs(mw) == Nat.add(Ref.labs(x), Ref.labs(y)) : Nat} =
        %ref.mode.labs(x, at) : {Ws.labs(mw) == Nat.add(_, Ref.labs(y)) : Nat}
        %ref.mode.labs(y, a2) : {Ws.labs(mw) == Nat.add(Mode.labs(m), _) : Nat}
        Equal.trans(Nat, Ws.labs(mw), Nat.add(Mode.labs(m), Ws.labs(Cd.Mode.words(l, Nil{}))), Nat.add(Mode.labs(m), Mode.labs(l)),
          mode.words.labs(m, Cd.Mode.words(l, Nil{})),
          Equal.cong(Nat, Nat, z => Nat.add(Mode.labs(m), z), Ws.labs(Cd.Mode.words(l, Nil{})), Mode.labs(l),
            Equal.trans(Nat, Ws.labs(Cd.Mode.words(l, Nil{})), Nat.add(Mode.labs(l), 0n), Mode.labs(l),
              mode.words.labs(l, Nil{}), K.add.zero(Mode.labs(l)))))
      +eks2 : {Ws.labs(ks2) == Nat.add(Nat.add(Ref.labs(x), Ref.labs(y)), Ws.labs(ks)) : Nat} =
        %emw : {Ws.labs(ks2) == Nat.add(_, Ws.labs(ks)) : Nat}
        ws.labs.rev(mw, ks)
      +erest : {Ws.labs(Cd.Instrs.words(rest, at2, ks2)) == Nat.add(Instrs.labs(rest), Nat.add(Nat.add(Ref.labs(x), Ref.labs(y)), Ws.labs(ks))) : Nat} =
        %eks2 : {Ws.labs(Cd.Instrs.words(rest, at2, ks2)) == Nat.add(Instrs.labs(rest), _) : Nat}
        instrs.words.labs(rest, at2, ks2)
      Equal.trans(Nat,
        Ws.labs(Cd.Modes.instr(m, l, Ma.Op.number(o), e, d, Cd.Instrs.words(rest, at2, ks2))),
        Nat.add(W32.labs(d), Ws.labs(Cd.Instrs.words(rest, at2, ks2))),
        Nat.add(Nat.add(Nat.add(W32.labs(d), Nat.add(Ref.labs(x), Ref.labs(y))), Instrs.labs(rest)), Ws.labs(ks)),
        modes.instr.labs(m, l, Ma.Op.number(o), e, d, Cd.Instrs.words(rest, at2, ks2)),
        Equal.trans(Nat,
          Nat.add(W32.labs(d), Ws.labs(Cd.Instrs.words(rest, at2, ks2))),
          Nat.add(W32.labs(d), Nat.add(Instrs.labs(rest), Nat.add(Nat.add(Ref.labs(x), Ref.labs(y)), Ws.labs(ks)))),
          Nat.add(Nat.add(Nat.add(W32.labs(d), Nat.add(Ref.labs(x), Ref.labs(y))), Instrs.labs(rest)), Ws.labs(ks)),
          Equal.cong(Nat, Nat, z => Nat.add(W32.labs(d), z),
            Ws.labs(Cd.Instrs.words(rest, at2, ks2)), Nat.add(Instrs.labs(rest), Nat.add(Nat.add(Ref.labs(x), Ref.labs(y)), Ws.labs(ks))), erest),
          Li.lineq([W32.labs(d), Ref.labs(x), Ref.labs(y), Instrs.labs(rest), Ws.labs(ks)],
            Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.v{4n}}}},
            Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}, Li.Ex.v{4n}}, {==})))

def out.body.labs(o: Cd.Out, +f: Nt.Fn, +k: Nat) -> {Body.labs(Cd.Out.body(o, f, k)) == Out.labs(o) : Nat}:
  match o:
    case Cd.Out{+n, _, +xs}:
      Equal.trans(Nat, Ws.labs(Cd.Instrs.words(xs, U32.shln(n, 2n), Nil{})), Nat.add(Instrs.labs(xs), 0n), Instrs.labs(xs),
        instrs.words.labs(xs, U32.shln(n, 2n), Nil{}), K.add.zero(Instrs.labs(xs)))

# Out combinator equalities
# -------------------------

def out.ins.labs(o: Cd.Out, +i: Cd.Instr) -> {Out.labs(Cd.Out.ins(o, i)) == Nat.add(Instr.labs(i), Out.labs(o)) : Nat}:
  match o:
    case Cd.Out{_, _, _}:
      {==}

def out.uses.labs(o: Cd.Out, +d: Nat) -> {Out.labs(Cd.Out.uses(o, d)) == Out.labs(o) : Nat}:
  match o:
    case Cd.Out{_, _, _}:
      {==}

def put.labs(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out) ->
  {Out.labs(Cd.Put(o, x, y, d, r)) == Nat.add(Nat.add(Ref.labs(x), Ref.labs(y)), Out.labs(r)) : Nat}:
  out.ins.labs(r, Cd.Instr{o, x, y, 0, Cd.Word32.k{U32.from_nat(d)}})

def give.labs(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out) ->
  {Out.labs(Cd.Give(o, x, y, d, r)) == Nat.add(Nat.add(Ref.labs(x), Ref.labs(y)), Out.labs(r)) : Nat}:
  Equal.trans(Nat, Out.labs(Cd.Out.uses(Cd.Put(o, x, y, d, r), d)), Out.labs(Cd.Put(o, x, y, d, r)),
    Nat.add(Nat.add(Ref.labs(x), Ref.labs(y)), Out.labs(r)),
    out.uses.labs(Cd.Put(o, x, y, d, r), d), put.labs(o, x, y, d, r))

def test.labs(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +k: U32, +r: Cd.Out) ->
  {Out.labs(Cd.Test(o, x, y, k, r)) == Nat.add(Nat.add(Ref.labs(x), Ref.labs(y)), Out.labs(r)) : Nat}:
  out.ins.labs(r, Cd.Instr{o, x, y, 0, Cd.Far(k, r)})

def go.labs(+k: U32, +r: Cd.Out) -> {Out.labs(Cd.Go(k, r)) == Out.labs(r) : Nat}:
  out.ins.labs(r, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(k, r)})

def last.labs(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +i: Nat, +d: Cd.Word32, +r: Cd.Out) ->
  {Out.labs(Cd.Last(o, x, y, i, d, r)) == Nat.add(Nat.add(W32.labs(d), Nat.add(Ref.labs(x), Ref.labs(y))), Out.labs(r)) : Nat}:
  out.ins.labs(r, Cd.Instr{o, x, y, U32.from_nat(i), d})

def host.put.labs(+s: U32, +x: Cd.Ref, +y: Cd.Ref, +r: Cd.Out) ->
  {Out.labs(Cd.Host.put(s, x, y, r)) == Nat.add(Nat.add(Ref.labs(x), Ref.labs(y)), Out.labs(r)) : Nat}:
  out.ins.labs(r, Cd.Instr{Ma.Op.host{}, x, y, 0, Cd.Word32.k{s}})

def reg.put.labs(+i: U32, +x: Cd.Ref, +r: Cd.Out) ->
  {Out.labs(Cd.Reg.put(i, x, r)) == Nat.add(Ref.labs(x), Out.labs(r)) : Nat}:
  Equal.trans(Nat, Out.labs(Cd.Reg.put(i, x, r)), Nat.add(Nat.add(Ref.labs(x), 0n), Out.labs(r)), Nat.add(Ref.labs(x), Out.labs(r)),
    out.ins.labs(r, Cd.Instr{Ma.Op.set{}, x, Cd.Ref.any{}, 0, Cd.Word32.k{i}}),
    Equal.cong(Nat, Nat, z => Nat.add(z, Out.labs(r)), Nat.add(Ref.labs(x), 0n), Ref.labs(x), K.add.zero(Ref.labs(x))))

def steps.join.labs(a: List<&2, Cd.Step>, +b: List<&2, Cd.Step>) ->
  {Steps.labs(Cd.Steps.join(a, b)) == Nat.add(Steps.labs(a), Steps.labs(b)) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{+st, +rest}:
      Equal.trans(Nat,
        Nat.add(Step.labs(st), Steps.labs(Cd.Steps.join(rest, b))),
        Nat.add(Step.labs(st), Nat.add(Steps.labs(rest), Steps.labs(b))),
        Nat.add(Nat.add(Step.labs(st), Steps.labs(rest)), Steps.labs(b)),
        Equal.cong(Nat, Nat, z => Nat.add(Step.labs(st), z),
          Steps.labs(Cd.Steps.join(rest, b)), Nat.add(Steps.labs(rest), Steps.labs(b)), steps.join.labs(rest, b)),
        Equal.sym(Nat, Nat.add(Nat.add(Step.labs(st), Steps.labs(rest)), Steps.labs(b)),
          Nat.add(Step.labs(st), Nat.add(Steps.labs(rest), Steps.labs(b))), K.add.assoc(Step.labs(st), Steps.labs(rest), Steps.labs(b))))

def steps.put.labs(ss: List<&2, Cd.Step>, +h: U32, +k: U32, +r: Cd.Out) ->
  {Out.labs(Cd.Steps.put(ss, h, k, r)) == Nat.add(Steps.labs(ss), Out.labs(r)) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{Cd.Step.need{+o, +x, +y}, +rest}:
      Equal.trans(Nat,
        Out.labs(Cd.Test(o, x, y, k, Cd.Steps.put(rest, h, k, r))),
        Nat.add(Nat.add(Ref.labs(x), Ref.labs(y)), Out.labs(Cd.Steps.put(rest, h, k, r))),
        Nat.add(Nat.add(Nat.add(Ref.labs(x), Ref.labs(y)), Steps.labs(rest)), Out.labs(r)),
        test.labs(o, x, y, k, Cd.Steps.put(rest, h, k, r)),
        Equal.trans(Nat,
          Nat.add(Nat.add(Ref.labs(x), Ref.labs(y)), Out.labs(Cd.Steps.put(rest, h, k, r))),
          Nat.add(Nat.add(Ref.labs(x), Ref.labs(y)), Nat.add(Steps.labs(rest), Out.labs(r))),
          Nat.add(Nat.add(Nat.add(Ref.labs(x), Ref.labs(y)), Steps.labs(rest)), Out.labs(r)),
          Equal.cong(Nat, Nat, z => Nat.add(Nat.add(Ref.labs(x), Ref.labs(y)), z),
            Out.labs(Cd.Steps.put(rest, h, k, r)), Nat.add(Steps.labs(rest), Out.labs(r)), steps.put.labs(rest, h, k, r)),
          Equal.sym(Nat, Nat.add(Nat.add(Nat.add(Ref.labs(x), Ref.labs(y)), Steps.labs(rest)), Out.labs(r)),
            Nat.add(Nat.add(Ref.labs(x), Ref.labs(y)), Nat.add(Steps.labs(rest), Out.labs(r))),
            K.add.assoc(Nat.add(Ref.labs(x), Ref.labs(y)), Steps.labs(rest), Out.labs(r)))))
    case Con{Cd.Step.hit{+o, +x, +y}, +rest}:
      Equal.trans(Nat,
        Out.labs(Cd.Test(Ma.Op.no{o}, x, y, h, Cd.Steps.put(rest, h, k, r))),
        Nat.add(Nat.add(Ref.labs(x), Ref.labs(y)), Out.labs(Cd.Steps.put(rest, h, k, r))),
        Nat.add(Nat.add(Nat.add(Ref.labs(x), Ref.labs(y)), Steps.labs(rest)), Out.labs(r)),
        test.labs(Ma.Op.no{o}, x, y, h, Cd.Steps.put(rest, h, k, r)),
        Equal.trans(Nat,
          Nat.add(Nat.add(Ref.labs(x), Ref.labs(y)), Out.labs(Cd.Steps.put(rest, h, k, r))),
          Nat.add(Nat.add(Ref.labs(x), Ref.labs(y)), Nat.add(Steps.labs(rest), Out.labs(r))),
          Nat.add(Nat.add(Nat.add(Ref.labs(x), Ref.labs(y)), Steps.labs(rest)), Out.labs(r)),
          Equal.cong(Nat, Nat, z => Nat.add(Nat.add(Ref.labs(x), Ref.labs(y)), z),
            Out.labs(Cd.Steps.put(rest, h, k, r)), Nat.add(Steps.labs(rest), Out.labs(r)), steps.put.labs(rest, h, k, r)),
          Equal.sym(Nat, Nat.add(Nat.add(Nat.add(Ref.labs(x), Ref.labs(y)), Steps.labs(rest)), Out.labs(r)),
            Nat.add(Nat.add(Ref.labs(x), Ref.labs(y)), Nat.add(Steps.labs(rest), Out.labs(r))),
            K.add.assoc(Nat.add(Ref.labs(x), Ref.labs(y)), Steps.labs(rest), Out.labs(r)))))

def calc.put.labs(c: Cd.Calc, +d: Nat, +r: Cd.Out) ->
  {Out.labs(Cd.Calc.put(c, d, r)) == Nat.add(Calc.labs(c), Out.labs(r)) : Nat}:
  match c:
    case Cd.Calc{+o, +x, +y}:
      give.labs(o, x, y, d, r)
    case Cd.Calc.two{+o, +x, +y, +p, +z}:
      +o1 = Cd.Give(p, Cd.Ref.local{d}, z, d, r)
      +e1 : {Out.labs(o1) == Nat.add(Ref.labs(z), Out.labs(r)) : Nat} = give.labs(p, Cd.Ref.local{d}, z, d, r)
      Equal.trans(Nat,
        Out.labs(Cd.Give(o, x, y, d, o1)),
        Nat.add(Nat.add(Ref.labs(x), Ref.labs(y)), Out.labs(o1)),
        Nat.add(Nat.add(Ref.labs(x), Nat.add(Ref.labs(y), Ref.labs(z))), Out.labs(r)),
        give.labs(o, x, y, d, o1),
        Equal.trans(Nat,
          Nat.add(Nat.add(Ref.labs(x), Ref.labs(y)), Out.labs(o1)),
          Nat.add(Nat.add(Ref.labs(x), Ref.labs(y)), Nat.add(Ref.labs(z), Out.labs(r))),
          Nat.add(Nat.add(Ref.labs(x), Nat.add(Ref.labs(y), Ref.labs(z))), Out.labs(r)),
          Equal.cong(Nat, Nat, w => Nat.add(Nat.add(Ref.labs(x), Ref.labs(y)), w), Out.labs(o1), Nat.add(Ref.labs(z), Out.labs(r)), e1),
          Li.lineq([Ref.labs(x), Ref.labs(y), Ref.labs(z), Out.labs(r)],
            Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}},
            Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}, {==})))

def grow.put.labs(+b: U32, +x: Cd.Ref, +d: Nat, +t: Nat, +r: Cd.Out) ->
  {Out.labs(Cd.Grow.put(b, x, d, t, r)) == Nat.add(Nat.add(Ref.labs(x), Ref.labs(x)), Out.labs(r)) : Nat}:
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
  +eno : {Out.labs(no) == Out.labs(r) : Nat} = give.labs(Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, d, r)
  +eyes : {Out.labs(yes) == Out.labs(r) : Nat} =
    Equal.trans(Nat, Out.labs(yes), Out.labs(Cd.Reg.put(p, l, Cd.Go(Cd.Out.count(r), no))), Out.labs(r),
      give.labs(Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, Cd.Reg.put(p, l, Cd.Go(Cd.Out.count(r), no))),
      Equal.trans(Nat, Out.labs(Cd.Reg.put(p, l, Cd.Go(Cd.Out.count(r), no))), Out.labs(Cd.Go(Cd.Out.count(r), no)), Out.labs(r),
        reg.put.labs(p, l, Cd.Go(Cd.Out.count(r), no)),
        Equal.trans(Nat, Out.labs(Cd.Go(Cd.Out.count(r), no)), Out.labs(no), Out.labs(r), go.labs(Cd.Out.count(r), no), eno)))
  +eask : {Out.labs(ask) == Out.labs(r) : Nat} =
    Equal.trans(Nat, Out.labs(ask), Out.labs(Cd.Reg.put(q, Cd.Ref.reg{2}, Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n, yes))), Out.labs(r),
      host.put.labs(Cd.Status.pages(), Cd.Const(b, 0), Cd.Ref.local{1n+t}, Cd.Reg.put(q, Cd.Ref.reg{2}, Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n, yes))),
      Equal.trans(Nat, Out.labs(Cd.Reg.put(q, Cd.Ref.reg{2}, Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n, yes))), Out.labs(Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n, yes)), Out.labs(r),
        reg.put.labs(q, Cd.Ref.reg{2}, Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n, yes)),
        Equal.trans(Nat, Out.labs(Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n, yes)), Out.labs(yes), Out.labs(r),
          test.labs(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n, yes), eyes)))
  +es3 : {Out.labs(s3) == Out.labs(r) : Nat} =
    Equal.trans(Nat, Out.labs(s3), Out.labs(s2), Out.labs(r),
      test.labs(Ma.Op.lt{}, l, Cd.Const(65536, 0), n, s2),
      Equal.trans(Nat, Out.labs(s2), Out.labs(s1), Out.labs(r),
        test.labs(Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), s1),
        Equal.trans(Nat, Out.labs(s1), Out.labs(ask), Out.labs(r), give.labs(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask), eask)))
  +es4 : {Out.labs(s4) == Nat.add(Ref.labs(x), Out.labs(r)) : Nat} =
    Equal.trans(Nat, Out.labs(s4), Nat.add(Ref.labs(x), Out.labs(s3)), Nat.add(Ref.labs(x), Out.labs(r)),
      give.labs(Ma.Op.add{}, Cd.Ref.reg{p}, x, t, s3),
      Equal.cong(Nat, Nat, z => Nat.add(Ref.labs(x), z), Out.labs(s3), Out.labs(r), es3))
  Equal.trans(Nat,
    Out.labs(Cd.Test(Ma.Op.lt{}, x, Cd.Const(65536, 0), n, s4)),
    Nat.add(Nat.add(Ref.labs(x), 0n), Out.labs(s4)),
    Nat.add(Nat.add(Ref.labs(x), Ref.labs(x)), Out.labs(r)),
    test.labs(Ma.Op.lt{}, x, Cd.Const(65536, 0), n, s4),
    Equal.trans(Nat,
      Nat.add(Nat.add(Ref.labs(x), 0n), Out.labs(s4)),
      Nat.add(Nat.add(Ref.labs(x), 0n), Nat.add(Ref.labs(x), Out.labs(r))),
      Nat.add(Nat.add(Ref.labs(x), Ref.labs(x)), Out.labs(r)),
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(Ref.labs(x), 0n), z), Out.labs(s4), Nat.add(Ref.labs(x), Out.labs(r)), es4),
      Li.lineq([Ref.labs(x), Out.labs(r)],
        Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}},
        Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==})))

# Arithmetic & Bool.pick helpers
# ------------------------------

def pick.steps.le(b: Bool, +a: List<&2, Cd.Step>, +c: List<&2, Cd.Step>, +bound: Nat,
  ha: {Nat.is_le(Steps.labs(a), bound) == True{} : Bool},
  hc: {Nat.is_le(Steps.labs(c), bound) == True{} : Bool}) ->
  {Nat.is_le(Steps.labs(Bool.pick(List<&2, Cd.Step>, b, a, c)), bound) == True{} : Bool}:
  match b:
    case True{}:
      ha
    case False{}:
      hc

def pick.step.le(b: Bool, +a: Cd.Step, +c: Cd.Step, +bound: Nat,
  ha: {Nat.is_le(Step.labs(a), bound) == True{} : Bool},
  hc: {Nat.is_le(Step.labs(c), bound) == True{} : Bool}) ->
  {Nat.is_le(Step.labs(Bool.pick(Cd.Step, b, a, c)), bound) == True{} : Bool}:
  match b:
    case True{}:
      ha
    case False{}:
      hc

def pick.out.le(b: Bool, +a: Cd.Out, +c: Cd.Out, +bound: Nat,
  ha: {Nat.is_le(Out.labs(a), bound) == True{} : Bool},
  hc: {Nat.is_le(Out.labs(c), bound) == True{} : Bool}) ->
  {Nat.is_le(Out.labs(Bool.pick(Cd.Out, b, a, c)), bound) == True{} : Bool}:
  match b:
    case True{}:
      ha
    case False{}:
      hc

def le.x0(+a: Nat, +b: Nat) -> {Nat.is_le(Nat.add(a, 0n), Nat.add(Nat.add(a, a), b)) == True{} : Bool}:
  Li.lin([a, b], Nil{}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==}, {==})

def le.xy(+a: Nat, +b: Nat) -> {Nat.is_le(Nat.add(a, b), Nat.add(Nat.add(a, a), b)) == True{} : Bool}:
  Li.lin([a, b], Nil{}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==}, {==})

def le.xx(+a: Nat, +b: Nat) -> {Nat.is_le(Nat.add(a, a), Nat.add(Nat.add(a, a), b)) == True{} : Bool}:
  Li.lin([a, b], Nil{}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==}, {==})

def le.x00(+a: Nat, +b: Nat) -> {Nat.is_le(Nat.add(a, Nat.add(0n, 0n)), Nat.add(Nat.add(a, a), b)) == True{} : Bool}:
  Li.lin([a, b], Nil{}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==}, {==})

def le.step.x0(+a: Nat, +b: Nat) -> {Nat.is_le(Nat.add(Nat.add(a, 0n), 0n), Nat.add(Nat.add(a, a), b)) == True{} : Bool}:
  Li.lin([a, b], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==}, {==})

def le.step.xy(+a: Nat, +b: Nat) -> {Nat.is_le(Nat.add(Nat.add(a, b), 0n), Nat.add(Nat.add(a, a), b)) == True{} : Bool}:
  Li.lin([a, b], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==}, {==})

def le.step.bits(+a: Nat, +b: Nat) -> {Nat.is_le(Nat.add(Nat.add(a, 0n), Nat.add(Nat.add(b, 0n), 0n)), Nat.add(Nat.add(a, a), b)) == True{} : Bool}:
  Li.lin([a, b], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==}, {==})

def le.step.lab(+a: Nat, +b: Nat) -> {Nat.is_le(Nat.add(Nat.add(a, 1n), 0n), Nat.add(1n, Nat.add(Nat.add(a, a), b))) == True{} : Bool}:
  Li.lin([a, b], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{1n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, {==}, {==})

# Linear O(size) upper bound directly on Native AST
# -------------------------------------------------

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

def Cell.labs(t: Nt.Cell) -> Nat:
  match t:
    case Nt.Cell.ctor{_, _}:
      1n
    case _:
      0n

def Wd.labs(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.ptr{t, _, _, _}:
      Cell.labs(t)
    case Nt.Wd.ctor{_}:
      1n
    case Nt.Wd.odd{_}:
      1n
    case Nt.Wd.lab{_}:
      1n
    case _:
      0n

def Exp.ref.labs(e: Nt.Exp) -> Nat:
  match e:
    case Nt.Exp.imm{w}:
      Wd.labs(w)
    case _:
      0n

def Exp.labs(e: Nt.Exp) -> Nat:
  match e:
    case Nt.Exp.loc{_}:
      0n
    case Nt.Exp.imm{w}:
      Wd.labs(w)
    case Nt.Exp.reg{_}:
      0n
    case Nt.Exp.load{x, _}:
      Exp.labs(x)
    case Nt.Exp.field{_, +x, _}:
      Nat.add(Exp.labs(x), Nat.mul(3n, Exp.ref.labs(x)))
    case Nt.Exp.byte{+x, +y}:
      Nat.add(Exp.labs(x), Nat.add(Exp.labs(y), Nat.add(Exp.ref.labs(x), Exp.ref.labs(y))))
    case Nt.Exp.op{_, +x, +y}:
      Nat.add(Exp.labs(x), Nat.add(Exp.labs(y), Nat.add(Nat.add(Exp.ref.labs(x), Exp.ref.labs(x)), Exp.ref.labs(y))))
    case Nt.Exp.if{o, +x, +y, a, b}:
      Nat.add(Test.labs(o),
        Nat.add(Nat.add(Nat.add(Exp.ref.labs(x), Exp.ref.labs(x)), Exp.ref.labs(y)),
          Nat.add(Exp.labs(x), Nat.add(Exp.labs(y), Nat.add(Exp.labs(a), Exp.labs(b))))))

def Exp.arg.labs(+e: Nt.Exp) -> Nat:
  Nat.add(Exp.labs(e), Exp.ref.labs(e))

def Exps.labs(es: List<&2, Nt.Exp>) -> Nat:
  match es:
    case Nil{}:
      0n
    case Con{e, rest}:
      Nat.add(Exp.arg.labs(e), Exps.labs(rest))

def Exps.only.labs(es: List<&2, Nt.Exp>) -> Nat:
  match es:
    case Nil{}:
      0n
    case Con{e, rest}:
      Nat.add(Exp.labs(e), Exps.only.labs(rest))

def Exps.refs.labs(es: List<&2, Nt.Exp>) -> Nat:
  match es:
    case Nil{}:
      0n
    case Con{e, rest}:
      Nat.add(Exp.ref.labs(e), Exps.refs.labs(rest))

def Ins.labs(c: Nt.Ins) -> Nat:
  match c:
    case Nt.Ins.let{e, d}:
      Nat.add(Exp.labs(e), Ins.labs(d))
    case Nt.Ins.if{o, +x, +y, a, b}:
      Nat.add(Test.labs(o),
        Nat.add(Nat.add(Nat.add(Exp.ref.labs(x), Exp.ref.labs(x)), Exp.ref.labs(y)),
          Nat.add(Exp.labs(x), Nat.add(Exp.labs(y), Nat.add(Ins.labs(a), Ins.labs(b))))))
    case Nt.Ins.cell{t, es, d}:
      Nat.add(Cell.labs(t), Nat.add(Exps.labs(es), Ins.labs(d)))
    case Nt.Ins.call{_, es, d}:
      Nat.add(Exps.labs(es), Ins.labs(d))
    case Nt.Ins.fix{o, +x, +y, a, _, es, d}:
      Nat.add(Test.labs(o),
        Nat.add(Nat.add(Nat.add(Exp.ref.labs(x), Exp.ref.labs(x)), Exp.ref.labs(y)),
          Nat.add(Exp.labs(x), Nat.add(Exp.labs(y), Nat.add(Exp.labs(a), Nat.add(Exps.labs(es), Ins.labs(d)))))))
    case Nt.Ins.store{a, _, e, d}:
      Nat.add(Exp.arg.labs(a), Nat.add(Exp.arg.labs(e), Ins.labs(d)))
    case Nt.Ins.set{_, e, d}:
      Nat.add(Exp.arg.labs(e), Ins.labs(d))
    case Nt.Ins.put{a, x, e, d}:
      Nat.add(Exp.arg.labs(a), Nat.add(Exp.arg.labs(x), Nat.add(Exp.arg.labs(e), Ins.labs(d))))
    case Nt.Ins.grow{+e, d}:
      Nat.add(Exp.labs(e), Nat.add(Nat.add(Exp.ref.labs(e), Exp.ref.labs(e)), Ins.labs(d)))
    case Nt.Ins.flat_get{e, d}:
      Nat.add(Exp.arg.labs(e), Ins.labs(d))
    case Nt.Ins.flat_set{a, e, d}:
      Nat.add(Exp.arg.labs(a), Nat.add(Exp.arg.labs(e), Ins.labs(d)))
    case Nt.Ins.flat_grow{+e, d}:
      Nat.add(Exp.labs(e), Nat.add(Nat.add(Exp.ref.labs(e), Exp.ref.labs(e)), Ins.labs(d)))
    case Nt.Ins.jump{_, es}:
      Exps.labs(es)
    case Nt.Ins.goto{e, es}:
      Nat.add(Exp.arg.labs(e), Exps.labs(es))
    case Nt.Ins.ret{e}:
      Exp.arg.labs(e)
    case Nt.Ins.trap{}:
      0n

def Fun.labs(f: Nt.Fun) -> Nat:
  match f:
    case Nt.Fun{_, _, c}:
      Ins.labs(c)

def Funs.labs(fs: List<&2, Nt.Fun>) -> Nat:
  match fs:
    case Nil{}:
      0n
    case Con{f, rest}:
      Nat.add(Fun.labs(f), Funs.labs(rest))

# Structural bounds: Wd, Ref, Test, Calc, Field
# ---------------------------------------------

def ptr.high.labs(t: Nt.Cell, +d: Bool, +u: Bool) -> {W32.labs(Cd.Ptr.high(t, d, u)) == Cell.labs(t) : Nat}:
  match t:
    case Nt.Cell.ctor{_, _}:
      {==}
    case Nt.Cell.pair{_}:
      {==}
    case Nt.Cell.con{}:
      {==}
    case Nt.Cell.fun{}:
      {==}
    case Nt.Cell.exp{}:
      {==}
    case Nt.Cell.frame{}:
      {==}

def wd.ref.labs(w: Nt.Wd) -> {Ref.labs(Cd.Wd.ref(w)) == Wd.labs(w) : Nat}:
  match w:
    case Nt.Wd.ptr{+t, +d, _, +u}:
      ptr.high.labs(t, d, u)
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

def load.ref.labs(ok: Bool, e: Nt.Exp, +i: Nat, +t: Nat) ->
  {Ref.labs(Maybe.default(&2, Cd.Ref, Cd.Load.ref(ok, e, i), Cd.Ref.local{t})) == 0n : Nat}:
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

def exp.ref.labs(e: Nt.Exp, +ok: Bool, +t: Nat) -> {Ref.labs(Cd.Exp.ref(e, ok, t)) == Exp.ref.labs(e) : Nat}:
  match e:
    case Nt.Exp.loc{_}:
      {==}
    case Nt.Exp.imm{+w}:
      wd.ref.labs(w)
    case Nt.Exp.reg{_}:
      {==}
    case Nt.Exp.load{+x, +i}:
      load.ref.labs(ok && Nat.is_lt(i, 1000n), x, i, t)
    case Nt.Exp.field{_, _, _}:
      {==}
    case Nt.Exp.byte{_, _}:
      {==}
    case Nt.Exp.op{_, _, _}:
      {==}
    case Nt.Exp.if{_, _, _, _, _}:
      {==}

def exp.ref.le(e: Nt.Exp) -> {Nat.is_le(Exp.ref.labs(e), Exp.labs(e)) == True{} : Bool}:
  match e:
    case Nt.Exp.loc{_}:
      {==}
    case Nt.Exp.imm{+w}:
      K.le.refl(Wd.labs(w))
    case Nt.Exp.reg{_}:
      {==}
    case Nt.Exp.load{+x, _}:
      K.le.of_zero(Exp.labs(x))
    case Nt.Exp.field{_, +x, _}:
      K.le.of_zero(Nat.add(Exp.labs(x), Nat.mul(3n, Exp.ref.labs(x))))
    case Nt.Exp.byte{+x, +y}:
      K.le.of_zero(Nat.add(Exp.labs(x), Nat.add(Exp.labs(y), Nat.add(Exp.ref.labs(x), Exp.ref.labs(y)))))
    case Nt.Exp.op{_, +x, +y}:
      K.le.of_zero(Nat.add(Exp.labs(x), Nat.add(Exp.labs(y), Nat.add(Nat.add(Exp.ref.labs(x), Exp.ref.labs(x)), Exp.ref.labs(y)))))
    case Nt.Exp.if{+o, +x, +y, +a, +b}:
      K.le.of_zero(Nat.add(Test.labs(o),
        Nat.add(Nat.add(Nat.add(Exp.ref.labs(x), Exp.ref.labs(x)), Exp.ref.labs(y)),
          Nat.add(Exp.labs(x), Nat.add(Exp.labs(y), Nat.add(Exp.labs(a), Exp.labs(b)))))))

def le.step.self(+a: Nat) -> {Nat.is_le(Nat.add(Nat.add(a, 0n), 0n), a) == True{} : Bool}:
  Li.lin([a], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.k{0n}}, Li.Ex.v{0n}, {==}, {==})

def le.step.one(+a: Nat) -> {Nat.is_le(Nat.add(Nat.add(a, 1n), 0n), Nat.add(1n, a)) == True{} : Bool}:
  Li.lin([a], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{1n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, {==}, {==})

def le.step.zero(+a: Nat) -> {Nat.is_le(Nat.add(Nat.add(a, 0n), 0n), Nat.add(1n, a)) == True{} : Bool}:
  Li.lin([a], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, {==}, {==})

def special.is.labs(s: Nt.Special, +x: Cd.Ref) ->
  {Nat.is_le(Steps.labs(Cd.Special.is(s, x)), Ref.labs(x)) == True{} : Bool}:
  match s:
    case Nt.Special.zero{}:
      le.step.self(Ref.labs(x))
    case Nt.Special.succ{}:
      le.step.self(Ref.labs(x))
    case Nt.Special.wnil{}:
      le.step.self(Ref.labs(x))
    case Nt.Special.wcon{}:
      le.step.self(Ref.labs(x))
    case Nt.Special.u32{}:
      le.step.self(Ref.labs(x))
    case Nt.Special.none{}:
      K.le.of_zero(Ref.labs(x))

def count.is.labs(n: Nat, +x: Cd.Ref) ->
  {Nat.is_le(Steps.labs(Cd.Count.is(n, x)), Ref.labs(x)) == True{} : Bool}:
  match n:
    case 0n:
      le.step.self(Ref.labs(x))
    case 1n++p:
      pick.steps.le(Nat.is_lt(p, 15n),
        [Cd.Step.need{Ma.Op.high{}, x, Cd.Const(47, U32.or(32, U32.from_nat(1n+p)))}],
        Cd.Never(x), Ref.labs(x), le.step.self(Ref.labs(x)), le.step.self(Ref.labs(x)))

def fields.is.some(+s0: Nt.Special, +n: Nat, +x: Cd.Ref) ->
  {Nat.is_le(Steps.labs(Con{Bool.pick(Cd.Step, Nat.is_eq(Cd.Special.count(s0), n),
    Cd.Step.hit{Ma.Op.kind{}, x, Cd.Packed()}, Cd.Step.need{Ma.Op.no{Ma.Op.kind{}}, x, Cd.Packed()}), Cd.Count.is(n, x)}),
    Nat.add(Ref.labs(x), Ref.labs(x))) == True{} : Bool}:
  +st = Bool.pick(Cd.Step, Nat.is_eq(Cd.Special.count(s0), n),
    Cd.Step.hit{Ma.Op.kind{}, x, Cd.Packed()}, Cd.Step.need{Ma.Op.no{Ma.Op.kind{}}, x, Cd.Packed()})
  +hx : {Nat.is_le(Nat.add(Ref.labs(x), 0n), Ref.labs(x)) == True{} : Bool} =
    Li.lin([Ref.labs(x)], Nil{}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{0n}, {==}, {==})
  +hs = pick.step.le(Nat.is_eq(Cd.Special.count(s0), n),
    Cd.Step.hit{Ma.Op.kind{}, x, Cd.Packed()}, Cd.Step.need{Ma.Op.no{Ma.Op.kind{}}, x, Cd.Packed()}, Ref.labs(x), hx, hx)
  Li.lin([Step.labs(st), Steps.labs(Cd.Count.is(n, x)), Ref.labs(x)],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}],
    Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}, {==}, (hs, (count.is.labs(n, x), {==})))

def fields.is.labs(s: Nt.Special, +n: Nat, +x: Cd.Ref) ->
  {Nat.is_le(Steps.labs(Cd.Fields.is(s, n, x)), Nat.add(Ref.labs(x), Ref.labs(x))) == True{} : Bool}:
  match s:
    case Nt.Special.none{}:
      Li.lin([Steps.labs(Cd.Count.is(n, x)), Ref.labs(x)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}, {==}, (count.is.labs(n, x), {==}))
    case Nt.Special.zero{}:
      fields.is.some(Nt.Special.zero{}, n, x)
    case Nt.Special.succ{}:
      fields.is.some(Nt.Special.succ{}, n, x)
    case Nt.Special.wnil{}:
      fields.is.some(Nt.Special.wnil{}, n, x)
    case Nt.Special.wcon{}:
      fields.is.some(Nt.Special.wcon{}, n, x)
    case Nt.Special.u32{}:
      fields.is.some(Nt.Special.u32{}, n, x)

def cell.is.labs(n: Nat, +k: List<&2, Word(8n)>, +x: Cd.Ref) ->
  {Nat.is_le(Steps.labs(Cd.Cell.is(n, k, x)), Nat.add(1n, Ref.labs(x))) == True{} : Bool}:
  match n:
    case 0n:
      le.step.one(Ref.labs(x))
    case 1n++p:
      pick.steps.le(Nat.is_lt(p, 15n),
        [Cd.Step.need{Ma.Op.high{}, x, Cd.Ref.const{Cd.Word32.k{4294967215}, Cd.Word32.high{k, U32.or(32, U32.from_nat(1n+p))}}}],
        Cd.Never(x), Nat.add(1n, Ref.labs(x)), le.step.one(Ref.labs(x)), le.step.zero(Ref.labs(x)))

def rel.steps.labs(r: Nt.Rel, +x: Cd.Ref, +y: Cd.Ref) ->
  {Nat.is_le(Steps.labs(Cd.Rel.steps(r, x, y)), Nat.add(Nat.add(Ref.labs(x), Ref.labs(x)), Ref.labs(y))) == True{} : Bool}:
  match r:
    case Nt.Rel.eq{}:
      le.step.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Rel.lt{}:
      le.step.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Rel.bit{}:
      le.step.x0(Ref.labs(x), Ref.labs(y))

def test.steps.labs(o: Nt.Test, +x: Cd.Ref, +y: Cd.Ref) ->
  {Nat.is_le(Steps.labs(Cd.Test.steps(o, x, y)), Nat.add(Test.labs(o), Nat.add(Nat.add(Ref.labs(x), Ref.labs(x)), Ref.labs(y)))) == True{} : Bool}:
  match o:
    case Nt.Test.eq{}:
      le.step.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Test.lt{}:
      le.step.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Test.is_ctor{}:
      le.step.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Test.ctor{+k}:
      +s1 = Cd.Special.is(Nt.Special.of(k), x)
      +s2 : List<&2, Cd.Step> = [Cd.Step.need{Ma.Op.kind{}, x, Cd.Label(k)}]
      %Equal.sym(Nat, Steps.labs(Cd.Steps.join(s1, s2)), Nat.add(Steps.labs(s1), Steps.labs(s2)), steps.join.labs(s1, s2)) :
        {Nat.is_le(_, Nat.add(1n, Nat.add(Nat.add(Ref.labs(x), Ref.labs(x)), Ref.labs(y)))) == True{} : Bool}
      Li.lin([Steps.labs(s1), Ref.labs(x), Ref.labs(y)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{1n}}, Li.Ex.k{0n}}},
        Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}},
        {==}, (special.is.labs(Nt.Special.of(k), x), {==}))
    case Nt.Test.count{+k, +n}:
      Li.lin([Steps.labs(Cd.Fields.is(Nt.Special.of(k), n, x)), Ref.labs(x), Ref.labs(y)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}},
        {==}, (fields.is.labs(Nt.Special.of(k), n, x), {==}))
    case Nt.Test.exact{+k, +n}:
      +s = Nt.Special.of(k)
      +p = Bool.pick(List<&2, Cd.Step>, Nat.is_eq(Cd.Special.count(s), n), Cd.Special.is(s, x), Nil{})
      +c = Cd.Cell.is(n, k, x)
      +hp = pick.steps.le(Nat.is_eq(Cd.Special.count(s), n), Cd.Special.is(s, x), Nil{}, Ref.labs(x), special.is.labs(s, x), K.le.of_zero(Ref.labs(x)))
      %Equal.sym(Nat, Steps.labs(Cd.Steps.join(p, c)), Nat.add(Steps.labs(p), Steps.labs(c)), steps.join.labs(p, c)) :
        {Nat.is_le(_, Nat.add(1n, Nat.add(Nat.add(Ref.labs(x), Ref.labs(x)), Ref.labs(y)))) == True{} : Bool}
      Li.lin([Steps.labs(p), Steps.labs(c), Ref.labs(x), Ref.labs(y)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}},
        {==}, (hp, (cell.is.labs(n, k, x), {==})))
    case Nt.Test.is_pair{}:
      le.step.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Test.pair{_}:
      le.step.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Test.live{}:
      le.step.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Test.fun{}:
      le.step.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Test.exp{}:
      le.step.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Test.is_lab{}:
      le.step.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Test.lab{_}:
      le.step.lab(Ref.labs(x), Ref.labs(y))
    case Nt.Test.same{}:
      le.step.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Test.rfl{}:
      le.step.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Test.nil{}:
      le.step.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Test.con{}:
      le.step.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Test.none{}:
      le.step.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Test.small{}:
      le.step.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Test.bits{}:
      le.step.bits(Ref.labs(x), Ref.labs(y))
    case Nt.Test.num{_}:
      le.step.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Test.rel{+r}:
      rel.steps.labs(r, x, y)
    case Nt.Test.ptr{}:
      le.step.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Test.data{}:
      le.step.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Test.fwd{}:
      le.step.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Test.arr{}:
      le.step.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Test.unique{}:
      le.step.x0(Ref.labs(x), Ref.labs(y))

def prim.calc.labs(p: Nt.Prim, +x: Cd.Ref, +y: Cd.Ref) ->
  {Nat.is_le(Calc.labs(Cd.Prim.calc(p, x, y)), Nat.add(Nat.add(Ref.labs(x), Ref.labs(x)), Ref.labs(y))) == True{} : Bool}:
  match p:
    case Nt.Prim.nat_add{}:
      le.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Prim.nat_sub{}:
      le.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Prim.nat_mul{}:
      le.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Prim.nat_double{}:
      le.xx(Ref.labs(x), Ref.labs(y))
    case Nt.Prim.nat_pred{}:
      le.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Prim.nat_div{}:
      le.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Prim.nat_mod{}:
      le.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Prim.u32_add{}:
      le.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Prim.u32_sub{}:
      le.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Prim.u32_mul{}:
      le.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Prim.u32_div{}:
      le.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Prim.u32_mod{}:
      le.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Prim.u32_and{}:
      le.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Prim.u32_or{}:
      le.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Prim.u32_xor{}:
      le.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Prim.u32_not{}:
      le.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Prim.u32_inc{}:
      le.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Prim.u32_shl{}:
      le.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Prim.u32_shr{}:
      le.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Prim.u32_shln{}:
      le.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Prim.u32_shrn{}:
      le.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Prim.u32_to_nat{}:
      le.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Prim.u32_count{_}:
      le.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Prim.u32_from_nat{}:
      le.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Prim.u32_fit{_}:
      le.x00(Ref.labs(x), Ref.labs(y))
    case Nt.Prim.word_u32{_}:
      le.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Prim.word_nat{_}:
      le.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Prim.u32_word{}:
      le.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Prim.word_tail{_}:
      le.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Prim.f32{_}:
      le.xy(Ref.labs(x), Ref.labs(y))

def op.calc.labs(o: Nt.Op, +x: Cd.Ref, +y: Cd.Ref) ->
  {Nat.is_le(Calc.labs(Cd.Op.calc(o, x, y)), Nat.add(Nat.add(Ref.labs(x), Ref.labs(x)), Ref.labs(y))) == True{} : Bool}:
  match o:
    case Nt.Op.q1{}:
      le.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Op.succ{}:
      le.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Op.cons{}:
      le.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Op.snoc{}:
      le.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Op.to_u32{}:
      le.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Op.label{}:
      le.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Op.build{}:
      le.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Op.odd{}:
      le.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Op.data{}:
      le.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Op.prim{+p}:
      prim.calc.labs(p, x, y)
    case Nt.Op.move{}:
      le.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Op.adr{}:
      le.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Op.fwd{}:
      le.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Op.size{}:
      le.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Op.plus{}:
      le.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Op.minus{}:
      le.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Op.at{}:
      le.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Op.span{}:
      le.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Op.add{}:
      le.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Op.sub{}:
      le.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Op.half{}:
      le.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Op.words{}:
      le.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Op.slot{}:
      le.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Op.left{}:
      le.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Op.right{}:
      le.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Op.from{}:
      le.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Op.count{}:
      le.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Op.arr{}:
      le.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Op.num{}:
      le.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Op.mul{}:
      le.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Op.u32_of_num{}:
      le.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Op.share{}:
      le.x0(Ref.labs(x), Ref.labs(y))
    case Nt.Op.keep{}:
      le.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Op.own{}:
      le.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Op.fresh{}:
      le.x0(Ref.labs(x), Ref.labs(y))

def special.field.labs(s: Nt.Special, i: Nat, +x: Cd.Ref) ->
  {Calc.labs(Cd.Special.field(s, i, x)) == Ref.labs(x) : Nat}:
  match s i:
    case Nt.Special.succ{} _:
      K.add.zero(Ref.labs(x))
    case Nt.Special.wcon{} 0n:
      K.add.zero(Ref.labs(x))
    case Nt.Special.wcon{} 1n+_:
      K.add.zero(Ref.labs(x))
    case Nt.Special.zero{} _:
      K.add.zero(Ref.labs(x))
    case Nt.Special.wnil{} _:
      K.add.zero(Ref.labs(x))
    case Nt.Special.u32{} _:
      K.add.zero(Ref.labs(x))
    case Nt.Special.none{} _:
      K.add.zero(Ref.labs(x))

def load.put.labs(+x: Cd.Ref, +i: Nat, +d: Nat, +r: Cd.Out) ->
  {Out.labs(Cd.Load.put(x, i, d, r)) == Nat.add(Ref.labs(x), Out.labs(r)) : Nat}:
  Equal.trans(Nat, Out.labs(Cd.Load.put(x, i, d, r)), Nat.add(Nat.add(Ref.labs(x), 0n), Out.labs(r)), Nat.add(Ref.labs(x), Out.labs(r)),
    give.labs(Ma.Op.load{}, x, Cd.Num(i), d, r),
    Equal.cong(Nat, Nat, z => Nat.add(z, Out.labs(r)), Nat.add(Ref.labs(x), 0n), Ref.labs(x), K.add.zero(Ref.labs(x))))

def field.put.some(+s0: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out) ->
  {Nat.is_le(Out.labs(Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(Cd.Load.put(x, i, d, r)),
    Cd.Calc.put(Cd.Special.field(s0, i, x), d, Cd.Go(Cd.Out.count(r), Cd.Load.put(x, i, d, r))))),
    Nat.add(Nat.mul(3n, Ref.labs(x)), Out.labs(r))) == True{} : Bool}:
  +cell = Cd.Load.put(x, i, d, r)
  +g = Cd.Go(Cd.Out.count(r), cell)
  +c = Cd.Calc.put(Cd.Special.field(s0, i, x), d, g)
  +ecell = load.put.labs(x, i, d, r)
  +eg : {Out.labs(g) == Nat.add(Ref.labs(x), Out.labs(r)) : Nat} =
    Equal.trans(Nat, Out.labs(g), Out.labs(cell), Nat.add(Ref.labs(x), Out.labs(r)), go.labs(Cd.Out.count(r), cell), ecell)
  +ec : {Out.labs(c) == Nat.add(Ref.labs(x), Nat.add(Ref.labs(x), Out.labs(r))) : Nat} =
    %special.field.labs(s0, i, x) : {Out.labs(c) == Nat.add(_, Nat.add(Ref.labs(x), Out.labs(r))) : Nat}
    %eg : {Out.labs(c) == Nat.add(Calc.labs(Cd.Special.field(s0, i, x)), _) : Nat}
    calc.put.labs(Cd.Special.field(s0, i, x), d, g)
  +et : {Out.labs(Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(cell), c)) ==
         Nat.add(Nat.add(Ref.labs(x), 0n), Nat.add(Ref.labs(x), Nat.add(Ref.labs(x), Out.labs(r)))) : Nat} =
    %ec : {Out.labs(Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(cell), c)) == Nat.add(Nat.add(Ref.labs(x), 0n), _) : Nat}
    test.labs(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(cell), c)
  %Equal.sym(Nat, Out.labs(Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(cell), c)),
    Nat.add(Nat.add(Ref.labs(x), 0n), Nat.add(Ref.labs(x), Nat.add(Ref.labs(x), Out.labs(r)))), et) :
    {Nat.is_le(_, Nat.add(Nat.mul(3n, Ref.labs(x)), Out.labs(r))) == True{} : Bool}
  Li.lin([Ref.labs(x), Out.labs(r)], Nil{},
    Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}},
    Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==}, {==})

def field.put.labs(s: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out) ->
  {Nat.is_le(Out.labs(Cd.Field.put(s, i, x, d, r)), Nat.add(Nat.mul(3n, Ref.labs(x)), Out.labs(r))) == True{} : Bool}:
  match s:
    case Nt.Special.none{}:
      %Equal.sym(Nat, Out.labs(Cd.Load.put(x, i, d, r)), Nat.add(Ref.labs(x), Out.labs(r)), load.put.labs(x, i, d, r)) :
        {Nat.is_le(_, Nat.add(Nat.mul(3n, Ref.labs(x)), Out.labs(r))) == True{} : Bool}
      Li.lin([Ref.labs(x), Out.labs(r)], Nil{},
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==}, {==})
    case Nt.Special.zero{}:
      field.put.some(Nt.Special.zero{}, i, x, d, r)
    case Nt.Special.succ{}:
      field.put.some(Nt.Special.succ{}, i, x, d, r)
    case Nt.Special.wnil{}:
      field.put.some(Nt.Special.wnil{}, i, x, d, r)
    case Nt.Special.wcon{}:
      field.put.some(Nt.Special.wcon{}, i, x, d, r)
    case Nt.Special.u32{}:
      field.put.some(Nt.Special.u32{}, i, x, d, r)

# Expressions, argument lists, cells, and instructions
# ----------------------------------------------------

def exp.put.labs(e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out) ->
  {Nat.is_le(Out.labs(Cd.Exp.put(e, d, t, r)), Nat.add(Exp.labs(e), Out.labs(r))) == True{} : Bool}:
  match e:
    case Nt.Exp.loc{+i}:
      %Equal.sym(Nat, Out.labs(Cd.Give(Ma.Op.move{}, Cd.Ref.local{i}, Cd.Ref.any{}, d, r)), Out.labs(r),
        give.labs(Ma.Op.move{}, Cd.Ref.local{i}, Cd.Ref.any{}, d, r)) :
        {Nat.is_le(_, Out.labs(r)) == True{} : Bool}
      K.le.refl(Out.labs(r))
    case Nt.Exp.imm{+w}:
      %Equal.sym(Nat, Out.labs(Cd.Give(Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, d, r)),
        Nat.add(Nat.add(Ref.labs(Cd.Wd.ref(w)), 0n), Out.labs(r)),
        give.labs(Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, d, r)) :
        {Nat.is_le(_, Nat.add(Wd.labs(w), Out.labs(r))) == True{} : Bool}
      %Equal.sym(Nat, Ref.labs(Cd.Wd.ref(w)), Wd.labs(w), wd.ref.labs(w)) :
        {Nat.is_le(Nat.add(Nat.add(_, 0n), Out.labs(r)), Nat.add(Wd.labs(w), Out.labs(r))) == True{} : Bool}
      Li.lin([Wd.labs(w), Out.labs(r)], Nil{},
        Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, {==})
    case Nt.Exp.reg{+i}:
      %Equal.sym(Nat, Out.labs(Cd.Give(Ma.Op.move{}, Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, Cd.Ref.any{}, d, r)), Out.labs(r),
        give.labs(Ma.Op.move{}, Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, Cd.Ref.any{}, d, r)) :
        {Nat.is_le(_, Out.labs(r)) == True{} : Bool}
      K.le.refl(Out.labs(r))
    case Nt.Exp.load{+x, +i}:
      +o0 = Cd.Give(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r)
      +o1 = Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r)
      +o2 = Cd.Load.put(Cd.Ref.local{t}, i, d, r)
      +h0 : {Nat.is_le(Out.labs(o0), Nat.add(Exp.labs(x), Out.labs(r))) == True{} : Bool} =
        %Equal.sym(Nat, Out.labs(o0), Nat.add(Nat.add(Ref.labs(Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t)), 0n), Out.labs(r)),
          give.labs(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r)) :
          {Nat.is_le(_, Nat.add(Exp.labs(x), Out.labs(r))) == True{} : Bool}
        %Equal.sym(Nat, Ref.labs(Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t)), 0n, exp.ref.labs(Nt.Exp.load{x, i}, True{}, t)) :
          {Nat.is_le(Nat.add(Nat.add(_, 0n), Out.labs(r)), Nat.add(Exp.labs(x), Out.labs(r))) == True{} : Bool}
        Li.lin([Exp.labs(x), Out.labs(r)], Nil{}, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, {==})
      +h1 : {Nat.is_le(Out.labs(o1), Nat.add(Exp.labs(x), Out.labs(r))) == True{} : Bool} =
        %Equal.sym(Nat, Out.labs(o1), Nat.add(Ref.labs(Cd.Exp.ref(x, False{}, t)), Out.labs(r)),
          load.put.labs(Cd.Exp.ref(x, False{}, t), i, d, r)) :
          {Nat.is_le(_, Nat.add(Exp.labs(x), Out.labs(r))) == True{} : Bool}
        %Equal.sym(Nat, Ref.labs(Cd.Exp.ref(x, False{}, t)), Exp.ref.labs(x), exp.ref.labs(x, False{}, t)) :
          {Nat.is_le(Nat.add(_, Out.labs(r)), Nat.add(Exp.labs(x), Out.labs(r))) == True{} : Bool}
        Li.lin([Exp.ref.labs(x), Exp.labs(x), Out.labs(r)],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}],
          Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, {==}, (exp.ref.le(x), {==}))
      +eo2 : {Out.labs(o2) == Out.labs(r) : Nat} = load.put.labs(Cd.Ref.local{t}, i, d, r)
      +h2 : {Nat.is_le(Out.labs(Cd.Exp.put(x, t, t, o2)), Nat.add(Exp.labs(x), Out.labs(r))) == True{} : Bool} =
        %eo2 :
          {Nat.is_le(Out.labs(Cd.Exp.put(x, t, t, o2)), Nat.add(Exp.labs(x), _)) == True{} : Bool}
        exp.put.labs(x, t, t, o2)
      pick.out.le(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.load{x, i}, True{})), o0,
        Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), o1, Cd.Exp.put(x, t, t, o2)),
        Nat.add(Exp.labs(x), Out.labs(r)), h0,
        pick.out.le(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), o1, Cd.Exp.put(x, t, t, o2),
          Nat.add(Exp.labs(x), Out.labs(r)), h1, h2))
    case Nt.Exp.field{+k, +x, +i}:
      +o = Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r)
      +ho : {Nat.is_le(Out.labs(o), Nat.add(Nat.mul(3n, Exp.ref.labs(x)), Out.labs(r))) == True{} : Bool} =
        %exp.ref.labs(x, False{}, t) :
          {Nat.is_le(Out.labs(o), Nat.add(Nat.mul(3n, _), Out.labs(r))) == True{} : Bool}
        field.put.labs(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r)
      +ht : {Nat.is_le(Out.labs(o), Nat.add(Nat.add(Exp.labs(x), Nat.mul(3n, Exp.ref.labs(x))), Out.labs(r))) == True{} : Bool} =
        Li.lin([Out.labs(o), Exp.labs(x), Exp.ref.labs(x), Out.labs(r)],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{2n}}, Li.Ex.v{3n}}}],
          Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{3n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}, {==}, (ho, {==}))
      +hf : {Nat.is_le(Out.labs(Cd.Exp.put(x, t, t, o)), Nat.add(Nat.add(Exp.labs(x), Nat.mul(3n, Exp.ref.labs(x))), Out.labs(r))) == True{} : Bool} =
        Li.lin([Out.labs(Cd.Exp.put(x, t, t, o)), Out.labs(o), Exp.labs(x), Exp.ref.labs(x), Out.labs(r)],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}},
           Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.v{4n}}}],
          Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.mul{3n, Li.Ex.v{3n}}}, Li.Ex.v{4n}}, {==}, (exp.put.labs(x, t, t, o), (ho, {==})))
      pick.out.le(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), o, Cd.Exp.put(x, t, t, o),
        Nat.add(Nat.add(Exp.labs(x), Nat.mul(3n, Exp.ref.labs(x))), Out.labs(r)), ht, hf)
    case Nt.Exp.byte{+x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +o = Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r)
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), o, Cd.Exp.put(y, u, u, o))
      +eo : {Out.labs(o) == Nat.add(Nat.add(Exp.ref.labs(x), Exp.ref.labs(y)), Out.labs(r)) : Nat} =
        %exp.ref.labs(x, True{}, t) :
          {Out.labs(o) == Nat.add(Nat.add(_, Exp.ref.labs(y)), Out.labs(r)) : Nat}
        %exp.ref.labs(y, ok, u) :
          {Out.labs(o) == Nat.add(Nat.add(Ref.labs(Cd.Exp.ref(x, True{}, t)), _), Out.labs(r)) : Nat}
        give.labs(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r)
      +ho : {Nat.is_le(Out.labs(o), Nat.add(Nat.add(Exp.ref.labs(x), Exp.ref.labs(y)), Out.labs(r))) == True{} : Bool} =
        %Equal.sym(Nat, Out.labs(o), Nat.add(Nat.add(Exp.ref.labs(x), Exp.ref.labs(y)), Out.labs(r)), eo) :
          {Nat.is_le(_, Nat.add(Nat.add(Exp.ref.labs(x), Exp.ref.labs(y)), Out.labs(r))) == True{} : Bool}
        K.le.refl(Nat.add(Nat.add(Exp.ref.labs(x), Exp.ref.labs(y)), Out.labs(r)))
      +hp : {Nat.is_le(Out.labs(p), Nat.add(Exp.labs(y), Nat.add(Nat.add(Exp.ref.labs(x), Exp.ref.labs(y)), Out.labs(r)))) == True{} : Bool} =
        pick.out.le(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), o, Cd.Exp.put(y, u, u, o),
          Nat.add(Exp.labs(y), Nat.add(Nat.add(Exp.ref.labs(x), Exp.ref.labs(y)), Out.labs(r))),
          Li.lin([Out.labs(o), Exp.labs(y), Exp.ref.labs(x), Exp.ref.labs(y), Out.labs(r)],
            [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}}],
            Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}}, {==}, (ho, {==})),
          Li.lin([Out.labs(Cd.Exp.put(y, u, u, o)), Out.labs(o), Exp.labs(y), Exp.ref.labs(x), Exp.ref.labs(y), Out.labs(r)],
            [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}},
             Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.v{5n}}}],
            Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.v{5n}}}, {==},
            (exp.put.labs(y, u, u, o), (ho, {==}))))
      +bnd = Nat.add(Nat.add(Exp.labs(x), Nat.add(Exp.labs(y), Nat.add(Exp.ref.labs(x), Exp.ref.labs(y)))), Out.labs(r))
      pick.out.le(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p), bnd,
        Li.lin([Out.labs(p), Exp.labs(x), Exp.labs(y), Exp.ref.labs(x), Exp.ref.labs(y), Out.labs(r)],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.v{5n}}}}],
          Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, Li.Ex.v{5n}}, {==}, (hp, {==})),
        Li.lin([Out.labs(Cd.Exp.put(x, t, t, p)), Out.labs(p), Exp.labs(x), Exp.labs(y), Exp.ref.labs(x), Exp.ref.labs(y), Out.labs(r)],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}},
           Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Ex.v{6n}}}}],
          Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}, Li.Ex.v{6n}}, {==},
          (exp.put.labs(x, t, t, p), (hp, {==}))))
    case Nt.Exp.op{+op, +x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +rx = Cd.Exp.ref(x, True{}, t)
      +ry = Cd.Exp.ref(y, ok, u)
      +c = Cd.Op.calc(op, rx, ry)
      +q = Cd.Calc.put(c, d, r)
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q))
      +hc : {Nat.is_le(Calc.labs(c), Nat.add(Nat.add(Exp.ref.labs(x), Exp.ref.labs(x)), Exp.ref.labs(y))) == True{} : Bool} =
        %exp.ref.labs(x, True{}, t) :
          {Nat.is_le(Calc.labs(c), Nat.add(Nat.add(_, _), Exp.ref.labs(y))) == True{} : Bool}
        %exp.ref.labs(y, ok, u) :
          {Nat.is_le(Calc.labs(c), Nat.add(Nat.add(Ref.labs(rx), Ref.labs(rx)), _)) == True{} : Bool}
        op.calc.labs(op, rx, ry)
      +hq : {Nat.is_le(Out.labs(q), Nat.add(Nat.add(Nat.add(Exp.ref.labs(x), Exp.ref.labs(x)), Exp.ref.labs(y)), Out.labs(r))) == True{} : Bool} =
        %Equal.sym(Nat, Out.labs(q), Nat.add(Calc.labs(c), Out.labs(r)), calc.put.labs(c, d, r)) :
          {Nat.is_le(_, Nat.add(Nat.add(Nat.add(Exp.ref.labs(x), Exp.ref.labs(x)), Exp.ref.labs(y)), Out.labs(r))) == True{} : Bool}
        Li.lin([Calc.labs(c), Exp.ref.labs(x), Exp.ref.labs(y), Out.labs(r)],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}],
          Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Ex.v{3n}}, {==}, (hc, {==}))
      +bp = Nat.add(Exp.labs(y), Nat.add(Nat.add(Nat.add(Exp.ref.labs(x), Exp.ref.labs(x)), Exp.ref.labs(y)), Out.labs(r)))
      +hp : {Nat.is_le(Out.labs(p), bp) == True{} : Bool} =
        pick.out.le(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q), bp,
          Li.lin([Out.labs(q), Exp.labs(y), Exp.ref.labs(x), Exp.ref.labs(y), Out.labs(r)],
            [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}, Li.Ex.v{4n}}}],
            Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}, Li.Ex.v{4n}}}, {==}, (hq, {==})),
          Li.lin([Out.labs(Cd.Exp.put(y, u, u, q)), Out.labs(q), Exp.labs(y), Exp.ref.labs(x), Exp.ref.labs(y), Out.labs(r)],
            [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}},
             Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}, Li.Ex.v{5n}}}],
            Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}, Li.Ex.v{5n}}}, {==},
            (exp.put.labs(y, u, u, q), (hq, {==}))))
      +bnd = Nat.add(Nat.add(Exp.labs(x), Nat.add(Exp.labs(y), Nat.add(Nat.add(Exp.ref.labs(x), Exp.ref.labs(x)), Exp.ref.labs(y)))), Out.labs(r))
      pick.out.le(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p), bnd,
        Li.lin([Out.labs(p), Exp.labs(x), Exp.labs(y), Exp.ref.labs(x), Exp.ref.labs(y), Out.labs(r)],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}, Li.Ex.v{5n}}}}],
          Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}}}, Li.Ex.v{5n}}, {==}, (hp, {==})),
        Li.lin([Out.labs(Cd.Exp.put(x, t, t, p)), Out.labs(p), Exp.labs(x), Exp.labs(y), Exp.ref.labs(x), Exp.ref.labs(y), Out.labs(r)],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}},
           Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{4n}}, Li.Ex.v{5n}}, Li.Ex.v{6n}}}}],
          Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{4n}}, Li.Ex.v{5n}}}}, Li.Ex.v{6n}}, {==},
          (exp.put.labs(x, t, t, p), (hp, {==}))))
    case Nt.Exp.if{+op, +x, +y, +a, +b}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +rx = Cd.Exp.ref(x, True{}, t)
      +ry = Cd.Exp.ref(y, ok, u)
      +m = Cd.Exp.put(b, d, t, r)
      +gm = Cd.Go(Cd.Out.count(r), m)
      +h = Cd.Exp.put(a, d, t, gm)
      +ss = Cd.Test.steps(op, rx, ry)
      +q = Cd.Steps.put(ss, Cd.Out.count(h), Cd.Out.count(m), h)
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q))
      +hm = exp.put.labs(b, d, t, r)
      +hh0 : {Nat.is_le(Out.labs(h), Nat.add(Exp.labs(a), Out.labs(m))) == True{} : Bool} =
        %go.labs(Cd.Out.count(r), m) : {Nat.is_le(Out.labs(h), Nat.add(Exp.labs(a), _)) == True{} : Bool}
        exp.put.labs(a, d, t, gm)
      +hh : {Nat.is_le(Out.labs(h), Nat.add(Exp.labs(a), Nat.add(Exp.labs(b), Out.labs(r)))) == True{} : Bool} =
        Li.lin([Out.labs(h), Out.labs(m), Exp.labs(a), Exp.labs(b), Out.labs(r)],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}},
           Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}],
          Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, {==}, (hh0, (hm, {==})))
      +hss : {Nat.is_le(Steps.labs(ss), Nat.add(Test.labs(op), Nat.add(Nat.add(Exp.ref.labs(x), Exp.ref.labs(x)), Exp.ref.labs(y)))) == True{} : Bool} =
        %exp.ref.labs(x, True{}, t) :
          {Nat.is_le(Steps.labs(ss), Nat.add(Test.labs(op), Nat.add(Nat.add(_, _), Exp.ref.labs(y)))) == True{} : Bool}
        %exp.ref.labs(y, ok, u) :
          {Nat.is_le(Steps.labs(ss), Nat.add(Test.labs(op), Nat.add(Nat.add(Ref.labs(rx), Ref.labs(rx)), _))) == True{} : Bool}
        test.steps.labs(op, rx, ry)
      +bq = Nat.add(Test.labs(op), Nat.add(Nat.add(Nat.add(Exp.ref.labs(x), Exp.ref.labs(x)), Exp.ref.labs(y)),
        Nat.add(Exp.labs(a), Nat.add(Exp.labs(b), Out.labs(r)))))
      +hq : {Nat.is_le(Out.labs(q), bq) == True{} : Bool} =
        %Equal.sym(Nat, Out.labs(q), Nat.add(Steps.labs(ss), Out.labs(h)), steps.put.labs(ss, Cd.Out.count(h), Cd.Out.count(m), h)) :
          {Nat.is_le(_, bq) == True{} : Bool}
        Li.lin([Steps.labs(ss), Out.labs(h), Test.labs(op), Exp.ref.labs(x), Exp.ref.labs(y), Exp.labs(a), Exp.labs(b), Out.labs(r)],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}}},
           Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}}}],
          Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}},
          Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}}}},
          {==}, (hss, (hh, {==})))
      +bp = Nat.add(Exp.labs(y), bq)
      +hp : {Nat.is_le(Out.labs(p), bp) == True{} : Bool} =
        pick.out.le(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q), bp,
          Li.lin([Out.labs(q), Exp.labs(y), bq],
            [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{2n}}],
            Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, {==}, (hq, {==})),
          Li.lin([Out.labs(Cd.Exp.put(y, u, u, q)), Out.labs(q), Exp.labs(y), bq],
            [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}},
             Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{3n}}],
            Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, {==}, (exp.put.labs(y, u, u, q), (hq, {==}))))
      +bnd = Nat.add(Exp.labs(Nt.Exp.if{op, x, y, a, b}), Out.labs(r))
      pick.out.le(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p), bnd,
        Li.lin([Out.labs(p), Exp.labs(x), Exp.labs(y), Test.labs(op), Exp.ref.labs(x), Exp.ref.labs(y), Exp.labs(a), Exp.labs(b), Out.labs(r)],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{4n}}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{8n}}}}}}}],
          Li.Ex.v{0n},
          Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{4n}}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}}}}}, Li.Ex.v{8n}},
          {==}, (hp, {==})),
        Li.lin([Out.labs(Cd.Exp.put(x, t, t, p)), Out.labs(p), Exp.labs(x), Exp.labs(y), Test.labs(op), Exp.ref.labs(x), Exp.ref.labs(y), Exp.labs(a), Exp.labs(b), Out.labs(r)],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}},
           Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{5n}}, Li.Ex.v{6n}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{9n}}}}}}}],
          Li.Ex.v{0n},
          Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{5n}}, Li.Ex.v{6n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{8n}}}}}}, Li.Ex.v{9n}},
          {==}, (exp.put.labs(x, t, t, p), (hp, {==}))))

def exp.need.labs(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out) ->
  {Nat.is_le(Out.labs(Cd.Exp.need(e, ok, t, r)), Nat.add(Exp.labs(e), Out.labs(r))) == True{} : Bool}:
  pick.out.le(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, ok)), r, Cd.Exp.put(e, t, t, r),
    Nat.add(Exp.labs(e), Out.labs(r)),
    Li.lin([Exp.labs(e), Out.labs(r)], Nil{}, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, {==}),
    exp.put.labs(e, t, t, r))

def args.one.labs(+one: Ma.Op, +x: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out) ->
  {Nat.is_le(Out.labs(Cd.Args.one(one, x, i, t, r)), Nat.add(Exp.arg.labs(x), Out.labs(r))) == True{} : Bool}:
  +o = Cd.Put(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r)
  +eo : {Out.labs(o) == Nat.add(Nat.add(Exp.ref.labs(x), 0n), Out.labs(r)) : Nat} =
    %exp.ref.labs(x, True{}, t) :
      {Out.labs(o) == Nat.add(Nat.add(_, 0n), Out.labs(r)) : Nat}
    put.labs(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r)
  +ho : {Nat.is_le(Out.labs(o), Nat.add(Exp.ref.labs(x), Out.labs(r))) == True{} : Bool} =
    %Equal.sym(Nat, Out.labs(o), Nat.add(Nat.add(Exp.ref.labs(x), 0n), Out.labs(r)), eo) :
      {Nat.is_le(_, Nat.add(Exp.ref.labs(x), Out.labs(r))) == True{} : Bool}
    Li.lin([Exp.ref.labs(x), Out.labs(r)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, {==})
  Li.lin([Out.labs(Cd.Exp.need(x, True{}, t, o)), Out.labs(o), Exp.labs(x), Exp.ref.labs(x), Out.labs(r)],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}},
     Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}],
    Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}, {==},
    (exp.need.labs(x, True{}, t, o), (ho, {==})))

def args.two.labs(+two: Ma.Op, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out) ->
  {Nat.is_le(Out.labs(Cd.Args.two(two, x, y, i, t, r)), Nat.add(Exp.arg.labs(x), Nat.add(Exp.arg.labs(y), Out.labs(r)))) == True{} : Bool}:
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  +o = Cd.Put(two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r)
  +eo : {Out.labs(o) == Nat.add(Nat.add(Exp.ref.labs(x), Exp.ref.labs(y)), Out.labs(r)) : Nat} =
    %exp.ref.labs(x, True{}, t) :
      {Out.labs(o) == Nat.add(Nat.add(_, Exp.ref.labs(y)), Out.labs(r)) : Nat}
    %exp.ref.labs(y, ok, u) :
      {Out.labs(o) == Nat.add(Nat.add(Ref.labs(Cd.Exp.ref(x, True{}, t)), _), Out.labs(r)) : Nat}
    put.labs(two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r)
  +ho : {Nat.is_le(Out.labs(o), Nat.add(Nat.add(Exp.ref.labs(x), Exp.ref.labs(y)), Out.labs(r))) == True{} : Bool} =
    %Equal.sym(Nat, Out.labs(o), Nat.add(Nat.add(Exp.ref.labs(x), Exp.ref.labs(y)), Out.labs(r)), eo) :
      {Nat.is_le(_, Nat.add(Nat.add(Exp.ref.labs(x), Exp.ref.labs(y)), Out.labs(r))) == True{} : Bool}
    K.le.refl(Nat.add(Nat.add(Exp.ref.labs(x), Exp.ref.labs(y)), Out.labs(r)))
  +ny = Cd.Exp.need(y, ok, u, o)
  Li.lin([Out.labs(Cd.Exp.need(x, True{}, t, ny)), Out.labs(ny), Out.labs(o), Exp.labs(x), Exp.ref.labs(x), Exp.labs(y), Exp.ref.labs(y), Out.labs(r)],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}},
     Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}},
     Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{6n}}, Li.Ex.v{7n}}}],
    Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}, Li.Ex.v{7n}}},
    {==}, (exp.need.labs(x, True{}, t, ny), (exp.need.labs(y, ok, u, o), (ho, {==}))))

def jump.put.labs(es: List<&2, Nt.Exp>, +f: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out) ->
  {Nat.is_le(Out.labs(Cd.Jump.put(es, f, i, t, r)), Nat.add(W32.labs(f), Nat.add(Exps.labs(es), Out.labs(r)))) == True{} : Bool}:
  match es:
    case Nil{}:
      %Equal.sym(Nat, Out.labs(Cd.Last(Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0n, f, r)),
        Nat.add(Nat.add(W32.labs(f), 0n), Out.labs(r)),
        last.labs(Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0n, f, r)) :
        {Nat.is_le(_, Nat.add(W32.labs(f), Out.labs(r))) == True{} : Bool}
      Li.lin([W32.labs(f), Out.labs(r)], Nil{},
        Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, {==})
    case Con{+x, Nil{}}:
      +o = Cd.Last(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r)
      +eo : {Out.labs(o) == Nat.add(Nat.add(W32.labs(f), Nat.add(Exp.ref.labs(x), 0n)), Out.labs(r)) : Nat} =
        %exp.ref.labs(x, False{}, t) :
          {Out.labs(o) == Nat.add(Nat.add(W32.labs(f), Nat.add(_, 0n)), Out.labs(r)) : Nat}
        last.labs(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r)
      +ho : {Nat.is_le(Out.labs(o), Nat.add(W32.labs(f), Nat.add(Exp.ref.labs(x), Out.labs(r)))) == True{} : Bool} =
        %Equal.sym(Nat, Out.labs(o), Nat.add(Nat.add(W32.labs(f), Nat.add(Exp.ref.labs(x), 0n)), Out.labs(r)), eo) :
          {Nat.is_le(_, Nat.add(W32.labs(f), Nat.add(Exp.ref.labs(x), Out.labs(r)))) == True{} : Bool}
        Li.lin([W32.labs(f), Exp.ref.labs(x), Out.labs(r)], Nil{},
          Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Ex.v{2n}},
          Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, {==}, {==})
      Li.lin([Out.labs(Cd.Exp.need(x, False{}, t, o)), Out.labs(o), W32.labs(f), Exp.labs(x), Exp.ref.labs(x), Out.labs(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.k{0n}}, Li.Ex.v{5n}}},
        {==}, (exp.need.labs(x, False{}, t, o), (ho, {==})))
    case Con{+x, Con{+y, Nil{}}}:
      +u = Cd.Exp.next(x, False{}, t)
      +o = Cd.Last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r)
      +eo : {Out.labs(o) == Nat.add(Nat.add(W32.labs(f), Nat.add(Exp.ref.labs(x), Exp.ref.labs(y))), Out.labs(r)) : Nat} =
        %exp.ref.labs(x, False{}, t) :
          {Out.labs(o) == Nat.add(Nat.add(W32.labs(f), Nat.add(_, Exp.ref.labs(y))), Out.labs(r)) : Nat}
        %exp.ref.labs(y, False{}, u) :
          {Out.labs(o) == Nat.add(Nat.add(W32.labs(f), Nat.add(Ref.labs(Cd.Exp.ref(x, False{}, t)), _)), Out.labs(r)) : Nat}
        last.labs(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r)
      +ho : {Nat.is_le(Out.labs(o), Nat.add(W32.labs(f), Nat.add(Nat.add(Exp.ref.labs(x), Exp.ref.labs(y)), Out.labs(r)))) == True{} : Bool} =
        %Equal.sym(Nat, Out.labs(o), Nat.add(Nat.add(W32.labs(f), Nat.add(Exp.ref.labs(x), Exp.ref.labs(y))), Out.labs(r)), eo) :
          {Nat.is_le(_, Nat.add(W32.labs(f), Nat.add(Nat.add(Exp.ref.labs(x), Exp.ref.labs(y)), Out.labs(r)))) == True{} : Bool}
        Li.lin([W32.labs(f), Exp.ref.labs(x), Exp.ref.labs(y), Out.labs(r)], Nil{},
          Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}},
          Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}, {==}, {==})
      +ny = Cd.Exp.need(y, False{}, u, o)
      Li.lin([Out.labs(Cd.Exp.need(x, False{}, t, ny)), Out.labs(ny), Out.labs(o), W32.labs(f), Exp.labs(x), Exp.ref.labs(x), Exp.labs(y), Exp.ref.labs(y), Out.labs(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{7n}}, Li.Ex.v{8n}}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}, Li.Ex.k{0n}}}, Li.Ex.v{8n}}},
        {==}, (exp.need.labs(x, False{}, t, ny), (exp.need.labs(y, False{}, u, o), (ho, {==}))))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +j = Cd.Jump.put(Con{z, rest}, f, 2n+i, t, r)
      Li.lin([Out.labs(Cd.Args.two(Ma.Op.arg_two{}, x, y, i, t, j)), Out.labs(j), W32.labs(f), Exp.arg.labs(x), Exp.arg.labs(y), Exps.labs(Con{z, rest}), Out.labs(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Ex.v{6n}}},
        {==}, (args.two.labs(Ma.Op.arg_two{}, x, y, i, t, j), (jump.put.labs(Con{z, rest}, f, 2n+i, t, r), {==})))

def goto.put.labs(es: List<&2, Nt.Exp>, +g: Nt.Exp, +n: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out) ->
  {Nat.is_le(Out.labs(Cd.Goto.put(es, g, n, i, t, r)), Nat.add(W32.labs(n), Nat.add(Exp.arg.labs(g), Nat.add(Exps.labs(es), Out.labs(r))))) == True{} : Bool}:
  match es:
    case Nil{}:
      +o = Cd.Last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n, r)
      +eo : {Out.labs(o) == Nat.add(Nat.add(W32.labs(n), Nat.add(Exp.ref.labs(g), 0n)), Out.labs(r)) : Nat} =
        %exp.ref.labs(g, False{}, t) :
          {Out.labs(o) == Nat.add(Nat.add(W32.labs(n), Nat.add(_, 0n)), Out.labs(r)) : Nat}
        last.labs(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n, r)
      +ho : {Nat.is_le(Out.labs(o), Nat.add(W32.labs(n), Nat.add(Exp.ref.labs(g), Out.labs(r)))) == True{} : Bool} =
        %Equal.sym(Nat, Out.labs(o), Nat.add(Nat.add(W32.labs(n), Nat.add(Exp.ref.labs(g), 0n)), Out.labs(r)), eo) :
          {Nat.is_le(_, Nat.add(W32.labs(n), Nat.add(Exp.ref.labs(g), Out.labs(r)))) == True{} : Bool}
        Li.lin([W32.labs(n), Exp.ref.labs(g), Out.labs(r)], Nil{},
          Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Ex.v{2n}},
          Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, {==}, {==})
      Li.lin([Out.labs(Cd.Exp.need(g, False{}, t, o)), Out.labs(o), W32.labs(n), Exp.labs(g), Exp.ref.labs(g), Out.labs(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.v{5n}}},
        {==}, (exp.need.labs(g, False{}, t, o), (ho, {==})))
    case Con{+y, Nil{}}:
      +u = Cd.Exp.next(g, False{}, t)
      +o = Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n, r)
      +eo : {Out.labs(o) == Nat.add(Nat.add(W32.labs(n), Nat.add(Exp.ref.labs(g), Exp.ref.labs(y))), Out.labs(r)) : Nat} =
        %exp.ref.labs(g, False{}, t) :
          {Out.labs(o) == Nat.add(Nat.add(W32.labs(n), Nat.add(_, Exp.ref.labs(y))), Out.labs(r)) : Nat}
        %exp.ref.labs(y, False{}, u) :
          {Out.labs(o) == Nat.add(Nat.add(W32.labs(n), Nat.add(Ref.labs(Cd.Exp.ref(g, False{}, t)), _)), Out.labs(r)) : Nat}
        last.labs(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n, r)
      +ho : {Nat.is_le(Out.labs(o), Nat.add(W32.labs(n), Nat.add(Nat.add(Exp.ref.labs(g), Exp.ref.labs(y)), Out.labs(r)))) == True{} : Bool} =
        %Equal.sym(Nat, Out.labs(o), Nat.add(Nat.add(W32.labs(n), Nat.add(Exp.ref.labs(g), Exp.ref.labs(y))), Out.labs(r)), eo) :
          {Nat.is_le(_, Nat.add(W32.labs(n), Nat.add(Nat.add(Exp.ref.labs(g), Exp.ref.labs(y)), Out.labs(r)))) == True{} : Bool}
        Li.lin([W32.labs(n), Exp.ref.labs(g), Exp.ref.labs(y), Out.labs(r)], Nil{},
          Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}},
          Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}, {==}, {==})
      +ny = Cd.Exp.need(y, False{}, u, o)
      Li.lin([Out.labs(Cd.Exp.need(g, False{}, t, ny)), Out.labs(ny), Out.labs(o), W32.labs(n), Exp.labs(g), Exp.ref.labs(g), Exp.labs(y), Exp.ref.labs(y), Out.labs(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{7n}}, Li.Ex.v{8n}}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}, Li.Ex.k{0n}}, Li.Ex.v{8n}}}},
        {==}, (exp.need.labs(g, False{}, t, ny), (exp.need.labs(y, False{}, u, o), (ho, {==}))))
    case Con{+x, Con{+y, Nil{}}}:
      +gt = Cd.Goto.put(Con{y, Nil{}}, g, n, 1n+i, t, r)
      Li.lin([Out.labs(Cd.Args.one(Ma.Op.arg{}, x, i, t, gt)), Out.labs(gt), W32.labs(n), Exp.arg.labs(g), Exp.arg.labs(x), Exps.labs(Con{y, Nil{}}), Out.labs(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Ex.v{6n}}}},
        {==}, (args.one.labs(Ma.Op.arg{}, x, i, t, gt), (goto.put.labs(Con{y, Nil{}}, g, n, 1n+i, t, r), {==})))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +gt = Cd.Goto.put(Con{z, rest}, g, n, 2n+i, t, r)
      Li.lin([Out.labs(Cd.Args.two(Ma.Op.arg_two{}, x, y, i, t, gt)), Out.labs(gt), W32.labs(n), Exp.arg.labs(g), Exp.arg.labs(x), Exp.arg.labs(y), Exps.labs(Con{z, rest}), Out.labs(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{1n}}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}, Li.Ex.v{7n}}}},
        {==}, (args.two.labs(Ma.Op.arg_two{}, x, y, i, t, gt), (goto.put.labs(Con{z, rest}, g, n, 2n+i, t, r), {==})))

def call.put.labs(es: List<&2, Nt.Exp>, +f: Cd.Ref, +d: Nat, +i: Nat, +t: Nat, +r: Cd.Out) ->
  {Nat.is_le(Out.labs(Cd.Call.put(es, f, d, i, t, r)), Nat.add(Ref.labs(f), Nat.add(Exps.labs(es), Out.labs(r)))) == True{} : Bool}:
  match es:
    case Nil{}:
      +o = Cd.Last(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r)
      +eo : {Out.labs(Cd.Out.uses(o, d)) == Nat.add(Ref.labs(f), Out.labs(r)) : Nat} =
        Equal.trans(Nat, Out.labs(Cd.Out.uses(o, d)), Out.labs(o), Nat.add(Ref.labs(f), Out.labs(r)),
          out.uses.labs(o, d), last.labs(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r))
      %Equal.sym(Nat, Out.labs(Cd.Out.uses(o, d)), Nat.add(Ref.labs(f), Out.labs(r)), eo) :
        {Nat.is_le(_, Nat.add(Ref.labs(f), Out.labs(r))) == True{} : Bool}
      K.le.refl(Nat.add(Ref.labs(f), Out.labs(r)))
    case Con{+x, Nil{}}:
      +l = Cd.Last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r)
      +o = Cd.Out.uses(l, d)
      +eo : {Out.labs(o) == Nat.add(Nat.add(Exp.ref.labs(x), Ref.labs(f)), Out.labs(r)) : Nat} =
        %exp.ref.labs(x, False{}, t) :
          {Out.labs(o) == Nat.add(Nat.add(_, Ref.labs(f)), Out.labs(r)) : Nat}
        Equal.trans(Nat, Out.labs(o), Out.labs(l), Nat.add(Nat.add(Ref.labs(Cd.Exp.ref(x, False{}, t)), Ref.labs(f)), Out.labs(r)),
          out.uses.labs(l, d), last.labs(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r))
      +ho : {Nat.is_le(Out.labs(o), Nat.add(Nat.add(Exp.ref.labs(x), Ref.labs(f)), Out.labs(r))) == True{} : Bool} =
        %Equal.sym(Nat, Out.labs(o), Nat.add(Nat.add(Exp.ref.labs(x), Ref.labs(f)), Out.labs(r)), eo) :
          {Nat.is_le(_, Nat.add(Nat.add(Exp.ref.labs(x), Ref.labs(f)), Out.labs(r))) == True{} : Bool}
        K.le.refl(Nat.add(Nat.add(Exp.ref.labs(x), Ref.labs(f)), Out.labs(r)))
      Li.lin([Out.labs(Cd.Exp.need(x, False{}, t, o)), Out.labs(o), Ref.labs(f), Exp.labs(x), Exp.ref.labs(x), Out.labs(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{2n}}, Li.Ex.v{5n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.k{0n}}, Li.Ex.v{5n}}},
        {==}, (exp.need.labs(x, False{}, t, o), (ho, {==})))
    case Con{+x, Con{+y, Nil{}}}:
      +cl = Cd.Call.put(Con{y, Nil{}}, f, d, 1n+i, t, r)
      Li.lin([Out.labs(Cd.Args.one(Ma.Op.call_arg{}, x, i, t, cl)), Out.labs(cl), Ref.labs(f), Exp.arg.labs(x), Exps.labs(Con{y, Nil{}}), Out.labs(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.v{5n}}},
        {==}, (args.one.labs(Ma.Op.call_arg{}, x, i, t, cl), (call.put.labs(Con{y, Nil{}}, f, d, 1n+i, t, r), {==})))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +cl = Cd.Call.put(Con{z, rest}, f, d, 2n+i, t, r)
      Li.lin([Out.labs(Cd.Args.two(Ma.Op.call_arg_two{}, x, y, i, t, cl)), Out.labs(cl), Ref.labs(f), Exp.arg.labs(x), Exp.arg.labs(y), Exps.labs(Con{z, rest}), Out.labs(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Ex.v{6n}}},
        {==}, (args.two.labs(Ma.Op.call_arg_two{}, x, y, i, t, cl), (call.put.labs(Con{z, rest}, f, d, 2n+i, t, r), {==})))

def exps.need.labs(es: List<&2, Nt.Exp>, +t: Nat, +r: Cd.Out) ->
  {Nat.is_le(Out.labs(Cd.Exps.need(es, t, r)), Nat.add(Exps.only.labs(es), Out.labs(r))) == True{} : Bool}:
  match es:
    case Nil{}:
      K.le.refl(Out.labs(r))
    case Con{+e, +rest}:
      +nx = Cd.Exps.need(rest, Cd.Exp.next(e, False{}, t), r)
      Li.lin([Out.labs(Cd.Exp.need(e, False{}, t, nx)), Out.labs(nx), Exp.labs(e), Exps.only.labs(rest), Out.labs(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}, {==},
        (exp.need.labs(e, False{}, t, nx), (exps.need.labs(rest, Cd.Exp.next(e, False{}, t), r), {==})))

def fields.put.labs(es: List<&2, Nt.Exp>, +i: Nat, +t: Nat, +r: Cd.Out) ->
  {Nat.is_le(Out.labs(Cd.Fields.put(es, i, t, r)), Nat.add(Exps.refs.labs(es), Out.labs(r))) == True{} : Bool}:
  match es:
    case Nil{}:
      K.le.refl(Out.labs(r))
    case Con{+x, Nil{}}:
      %Equal.sym(Nat, Out.labs(Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, r)),
        Nat.add(Nat.add(Ref.labs(Cd.Exp.ref(x, False{}, t)), 0n), Out.labs(r)),
        put.labs(Ma.Op.cell{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, r)) :
        {Nat.is_le(_, Nat.add(Nat.add(Exp.ref.labs(x), 0n), Out.labs(r))) == True{} : Bool}
      %Equal.sym(Nat, Ref.labs(Cd.Exp.ref(x, False{}, t)), Exp.ref.labs(x), exp.ref.labs(x, False{}, t)) :
        {Nat.is_le(Nat.add(Nat.add(_, 0n), Out.labs(r)), Nat.add(Nat.add(Exp.ref.labs(x), 0n), Out.labs(r))) == True{} : Bool}
      K.le.refl(Nat.add(Nat.add(Exp.ref.labs(x), 0n), Out.labs(r)))
    case Con{+x, Con{+y, +rest}}:
      +u = Cd.Exp.next(x, False{}, t)
      +v = Cd.Exp.next(y, False{}, u)
      +fp = Cd.Fields.put(rest, 2n+i, v, r)
      %Equal.sym(Nat, Out.labs(Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, fp)),
        Nat.add(Nat.add(Ref.labs(Cd.Exp.ref(x, False{}, t)), Ref.labs(Cd.Exp.ref(y, False{}, u))), Out.labs(fp)),
        put.labs(Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, fp)) :
        {Nat.is_le(_, Nat.add(Nat.add(Exp.ref.labs(x), Nat.add(Exp.ref.labs(y), Exps.refs.labs(rest))), Out.labs(r))) == True{} : Bool}
      %Equal.sym(Nat, Ref.labs(Cd.Exp.ref(x, False{}, t)), Exp.ref.labs(x), exp.ref.labs(x, False{}, t)) :
        {Nat.is_le(Nat.add(Nat.add(_, Ref.labs(Cd.Exp.ref(y, False{}, u))), Out.labs(fp)), Nat.add(Nat.add(Exp.ref.labs(x), Nat.add(Exp.ref.labs(y), Exps.refs.labs(rest))), Out.labs(r))) == True{} : Bool}
      %Equal.sym(Nat, Ref.labs(Cd.Exp.ref(y, False{}, u)), Exp.ref.labs(y), exp.ref.labs(y, False{}, u)) :
        {Nat.is_le(Nat.add(Nat.add(Exp.ref.labs(x), _), Out.labs(fp)), Nat.add(Nat.add(Exp.ref.labs(x), Nat.add(Exp.ref.labs(y), Exps.refs.labs(rest))), Out.labs(r))) == True{} : Bool}
      Li.lin([Out.labs(fp), Exp.ref.labs(x), Exp.ref.labs(y), Exps.refs.labs(rest), Out.labs(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}],
        Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.v{0n}},
        Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}},
        {==}, (fields.put.labs(rest, 2n+i, v, r), {==}))

def exps.split(es: List<&2, Nt.Exp>) -> {Nat.add(Exps.only.labs(es), Exps.refs.labs(es)) == Exps.labs(es) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      %exps.split(rest) : {Nat.add(Nat.add(Exp.labs(e), Exps.only.labs(rest)), Nat.add(Exp.ref.labs(e), Exps.refs.labs(rest))) == Nat.add(Nat.add(Exp.labs(e), Exp.ref.labs(e)), _) : Nat}
      Li.lineq([Exp.labs(e), Exps.only.labs(rest), Exp.ref.labs(e), Exps.refs.labs(rest)],
        Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}},
        Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}, {==})

def cell.fields.gen(+es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out) ->
  {Nat.is_le(Out.labs(Cd.Exps.need(es, i, Cd.Fields.put(es, 0n, i, r))), Nat.add(Exps.labs(es), Out.labs(r))) == True{} : Bool}:
  +fp = Cd.Fields.put(es, 0n, i, r)
  %exps.split(es) : {Nat.is_le(Out.labs(Cd.Exps.need(es, i, fp)), Nat.add(_, Out.labs(r))) == True{} : Bool}
  Li.lin([Out.labs(Cd.Exps.need(es, i, fp)), Out.labs(fp), Exps.only.labs(es), Exps.refs.labs(es), Out.labs(r)],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}},
     Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}],
    Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}, {==},
    (exps.need.labs(es, i, fp), (fields.put.labs(es, 0n, i, r), {==})))

def cell.fields.two(+x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out) ->
  {Nat.is_le(Out.labs(Cd.Exp.need(x, True{}, i, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, i), Cd.Exp.next(x, True{}, i),
    Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, i), Cd.Exp.next(x, True{}, i)), 0n, r)))),
    Nat.add(Exps.labs([x, y]), Out.labs(r))) == True{} : Bool}:
  Li.lin([Out.labs(Cd.Args.two(Ma.Op.cell_two{}, x, y, 0n, i, r)), Exp.arg.labs(x), Exp.arg.labs(y), Out.labs(r)],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}],
    Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{0n}}}, Li.Ex.v{3n}},
    {==}, (args.two.labs(Ma.Op.cell_two{}, x, y, 0n, i, r), {==}))

def cell.fields.labs(ty: Nt.Cell, es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out) ->
  {Nat.is_le(Out.labs(Cd.Cell.fields(ty, es, i, r)), Nat.add(Exps.labs(es), Out.labs(r))) == True{} : Bool}:
  match ty es:
    case Nt.Cell.pair{Bk.Quan.Q0{}} Con{+x, Con{+y, Nil{}}}:
      +u = Cd.Exp.next(x, False{}, i)
      +o1 = Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r)
      +o2 = Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, o1)
      +eo1 : {Out.labs(o1) == Nat.add(Exp.ref.labs(x), Out.labs(r)) : Nat} =
        %exp.ref.labs(x, False{}, i) :
          {Out.labs(o1) == Nat.add(_, Out.labs(r)) : Nat}
        put.labs(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r)
      +eo2 : {Out.labs(o2) == Nat.add(Nat.add(Exp.ref.labs(y), 0n), Nat.add(Exp.ref.labs(x), Out.labs(r))) : Nat} =
        %exp.ref.labs(y, True{}, u) :
          {Out.labs(o2) == Nat.add(Nat.add(_, 0n), Nat.add(Exp.ref.labs(x), Out.labs(r))) : Nat}
        %eo1 : {Out.labs(o2) == Nat.add(Nat.add(Ref.labs(Cd.Exp.ref(y, True{}, u)), 0n), _) : Nat}
        put.labs(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, o1)
      +ho2 : {Nat.is_le(Out.labs(o2), Nat.add(Exp.ref.labs(y), Nat.add(Exp.ref.labs(x), Out.labs(r)))) == True{} : Bool} =
        %Equal.sym(Nat, Out.labs(o2), Nat.add(Nat.add(Exp.ref.labs(y), 0n), Nat.add(Exp.ref.labs(x), Out.labs(r))), eo2) :
          {Nat.is_le(_, Nat.add(Exp.ref.labs(y), Nat.add(Exp.ref.labs(x), Out.labs(r)))) == True{} : Bool}
        Li.lin([Exp.ref.labs(y), Exp.ref.labs(x), Out.labs(r)], Nil{},
          Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}},
          Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, {==}, {==})
      +ny = Cd.Exp.need(y, True{}, u, o2)
      Li.lin([Out.labs(Cd.Exp.need(x, False{}, i, ny)), Out.labs(ny), Out.labs(o2), Exp.labs(x), Exp.ref.labs(x), Exp.labs(y), Exp.ref.labs(y), Out.labs(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{7n}}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}, Li.Ex.k{0n}}}, Li.Ex.v{7n}},
        {==}, (exp.need.labs(x, False{}, i, ny), (exp.need.labs(y, True{}, u, o2), (ho2, {==}))))
    case Nt.Cell.pair{Bk.Quan.Q1{}} Con{+x, Con{+y, Nil{}}}:
      cell.fields.two(x, y, i, r)
    case Nt.Cell.pair{Bk.Quan.Q2{}} Con{+x, Con{+y, Nil{}}}:
      cell.fields.two(x, y, i, r)
    case Nt.Cell.ctor{_, _} Con{+x, Con{+y, Nil{}}}:
      cell.fields.two(x, y, i, r)
    case Nt.Cell.con{} Con{+x, Con{+y, Nil{}}}:
      cell.fields.two(x, y, i, r)
    case Nt.Cell.fun{} Con{+x, Con{+y, Nil{}}}:
      cell.fields.two(x, y, i, r)
    case Nt.Cell.exp{} Con{+x, Con{+y, Nil{}}}:
      cell.fields.two(x, y, i, r)
    case Nt.Cell.frame{} Con{+x, Con{+y, Nil{}}}:
      cell.fields.two(x, y, i, r)
    case Nt.Cell.pair{Bk.Quan.Q0{}} Nil{}:
      K.le.refl(Out.labs(r))
    case Nt.Cell.pair{Bk.Quan.Q1{}} Nil{}:
      K.le.refl(Out.labs(r))
    case Nt.Cell.pair{Bk.Quan.Q2{}} Nil{}:
      K.le.refl(Out.labs(r))
    case Nt.Cell.ctor{_, _} Nil{}:
      K.le.refl(Out.labs(r))
    case Nt.Cell.con{} Nil{}:
      K.le.refl(Out.labs(r))
    case Nt.Cell.fun{} Nil{}:
      K.le.refl(Out.labs(r))
    case Nt.Cell.exp{} Nil{}:
      K.le.refl(Out.labs(r))
    case Nt.Cell.frame{} Nil{}:
      K.le.refl(Out.labs(r))
    case Nt.Cell.pair{Bk.Quan.Q0{}} Con{+x, Nil{}}:
      cell.fields.gen([x], i, r)
    case Nt.Cell.pair{Bk.Quan.Q1{}} Con{+x, Nil{}}:
      cell.fields.gen([x], i, r)
    case Nt.Cell.pair{Bk.Quan.Q2{}} Con{+x, Nil{}}:
      cell.fields.gen([x], i, r)
    case Nt.Cell.ctor{_, _} Con{+x, Nil{}}:
      cell.fields.gen([x], i, r)
    case Nt.Cell.con{} Con{+x, Nil{}}:
      cell.fields.gen([x], i, r)
    case Nt.Cell.fun{} Con{+x, Nil{}}:
      cell.fields.gen([x], i, r)
    case Nt.Cell.exp{} Con{+x, Nil{}}:
      cell.fields.gen([x], i, r)
    case Nt.Cell.frame{} Con{+x, Nil{}}:
      cell.fields.gen([x], i, r)
    case Nt.Cell.pair{Bk.Quan.Q0{}} Con{+x, Con{+y, Con{+z, +rest}}}:
      cell.fields.gen(Con{x, Con{y, Con{z, rest}}}, i, r)
    case Nt.Cell.pair{Bk.Quan.Q1{}} Con{+x, Con{+y, Con{+z, +rest}}}:
      cell.fields.gen(Con{x, Con{y, Con{z, rest}}}, i, r)
    case Nt.Cell.pair{Bk.Quan.Q2{}} Con{+x, Con{+y, Con{+z, +rest}}}:
      cell.fields.gen(Con{x, Con{y, Con{z, rest}}}, i, r)
    case Nt.Cell.ctor{_, _} Con{+x, Con{+y, Con{+z, +rest}}}:
      cell.fields.gen(Con{x, Con{y, Con{z, rest}}}, i, r)
    case Nt.Cell.con{} Con{+x, Con{+y, Con{+z, +rest}}}:
      cell.fields.gen(Con{x, Con{y, Con{z, rest}}}, i, r)
    case Nt.Cell.fun{} Con{+x, Con{+y, Con{+z, +rest}}}:
      cell.fields.gen(Con{x, Con{y, Con{z, rest}}}, i, r)
    case Nt.Cell.exp{} Con{+x, Con{+y, Con{+z, +rest}}}:
      cell.fields.gen(Con{x, Con{y, Con{z, rest}}}, i, r)
    case Nt.Cell.frame{} Con{+x, Con{+y, Con{+z, +rest}}}:
      cell.fields.gen(Con{x, Con{y, Con{z, rest}}}, i, r)

def cell.put.labs(+t: Nt.Cell, +es: List<&2, Nt.Exp>, +n: Nat, +r: Cd.Out) ->
  {Nat.is_le(Out.labs(Cd.Cell.put(t, es, n, r)), Nat.add(Cell.labs(t), Nat.add(Exps.labs(es), Out.labs(r)))) == True{} : Bool}:
  +hd : Cd.Ref = Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(t, False{}, True{})}
  +o = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(t), 0), hd, n, r)
  +eo : {Out.labs(o) == Nat.add(Cell.labs(t), Out.labs(r)) : Nat} =
    %ptr.high.labs(t, False{}, True{}) :
      {Out.labs(o) == Nat.add(_, Out.labs(r)) : Nat}
    give.labs(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(t), 0), hd, n, r)
  +ho : {Nat.is_le(Out.labs(o), Nat.add(Cell.labs(t), Out.labs(r))) == True{} : Bool} =
    %Equal.sym(Nat, Out.labs(o), Nat.add(Cell.labs(t), Out.labs(r)), eo) :
      {Nat.is_le(_, Nat.add(Cell.labs(t), Out.labs(r))) == True{} : Bool}
    K.le.refl(Nat.add(Cell.labs(t), Out.labs(r)))
  Li.lin([Out.labs(Cd.Cell.fields(t, es, n, o)), Out.labs(o), Cell.labs(t), Exps.labs(es), Out.labs(r)],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}},
     Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}],
    Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, {==},
    (cell.fields.labs(t, es, n, o), (ho, {==})))

def ins.code.labs(c: Nt.Ins, +n: Nat, +r: Cd.Out) ->
  {Nat.is_le(Out.labs(Cd.Ins.code(c, n, r)), Nat.add(Ins.labs(c), Out.labs(r))) == True{} : Bool}:
  match c:
    case Nt.Ins.let{+e, +d}:
      +cd = Cd.Ins.code(d, 1n+n, r)
      Li.lin([Out.labs(Cd.Exp.put(e, n, n, cd)), Out.labs(cd), Exp.labs(e), Ins.labs(d), Out.labs(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}, {==},
        (exp.put.labs(e, n, n, cd), (ins.code.labs(d, 1n+n, r), {==})))
    case Nt.Ins.if{+o, +x, +y, +a, +b}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +rx = Cd.Exp.ref(x, True{}, n)
      +ry = Cd.Exp.ref(y, ok, u)
      +m = Cd.Ins.code(b, n, r)
      +h = Cd.Ins.code(a, n, m)
      +ss = Cd.Test.steps(o, rx, ry)
      +st = Cd.Steps.put(ss, Cd.Out.count(h), Cd.Out.count(m), h)
      +ny = Cd.Exp.need(y, ok, u, st)
      +hss : {Nat.is_le(Steps.labs(ss), Nat.add(Test.labs(o), Nat.add(Nat.add(Exp.ref.labs(x), Exp.ref.labs(x)), Exp.ref.labs(y)))) == True{} : Bool} =
        %exp.ref.labs(x, True{}, n) :
          {Nat.is_le(Steps.labs(ss), Nat.add(Test.labs(o), Nat.add(Nat.add(_, _), Exp.ref.labs(y)))) == True{} : Bool}
        %exp.ref.labs(y, ok, u) :
          {Nat.is_le(Steps.labs(ss), Nat.add(Test.labs(o), Nat.add(Nat.add(Ref.labs(rx), Ref.labs(rx)), _))) == True{} : Bool}
        test.steps.labs(o, rx, ry)
      +hst : {Nat.is_le(Out.labs(st), Nat.add(Steps.labs(ss), Out.labs(h))) == True{} : Bool} =
        %Equal.sym(Nat, Out.labs(st), Nat.add(Steps.labs(ss), Out.labs(h)), steps.put.labs(ss, Cd.Out.count(h), Cd.Out.count(m), h)) :
          {Nat.is_le(_, Nat.add(Steps.labs(ss), Out.labs(h))) == True{} : Bool}
        K.le.refl(Nat.add(Steps.labs(ss), Out.labs(h)))
      +hhm : {Nat.is_le(Out.labs(st), Nat.add(Test.labs(o), Nat.add(Nat.add(Nat.add(Exp.ref.labs(x), Exp.ref.labs(x)), Exp.ref.labs(y)),
        Nat.add(Ins.labs(a), Nat.add(Ins.labs(b), Out.labs(r)))))) == True{} : Bool} =
        Li.lin([Out.labs(st), Steps.labs(ss), Out.labs(h), Out.labs(m), Test.labs(o), Exp.ref.labs(x), Exp.ref.labs(y), Ins.labs(a), Ins.labs(b), Out.labs(r)],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}},
           Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{5n}}, Li.Ex.v{6n}}}},
           Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{3n}}},
           Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{9n}}}],
          Li.Ex.v{0n},
          Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{5n}}, Li.Ex.v{6n}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{9n}}}}},
          {==}, (hst, (hss, (ins.code.labs(a, n, m), (ins.code.labs(b, n, r), {==})))))
      Li.lin([Out.labs(Cd.Exp.need(x, True{}, n, ny)), Out.labs(ny), Out.labs(st), Test.labs(o), Exp.ref.labs(x), Exp.ref.labs(y), Exp.labs(x), Exp.labs(y), Ins.labs(a), Ins.labs(b), Out.labs(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{4n}}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.v{10n}}}}}}],
        Li.Ex.v{0n},
        Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{4n}}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{9n}}}}}}, Li.Ex.v{10n}},
        {==}, (exp.need.labs(x, True{}, n, ny), (exp.need.labs(y, ok, u, st), (hhm, {==}))))
    case Nt.Ins.cell{+t, +es, +d}:
      +cd = Cd.Ins.code(d, 1n+n, r)
      Li.lin([Out.labs(Cd.Cell.put(t, es, n, cd)), Out.labs(cd), Cell.labs(t), Exps.labs(es), Ins.labs(d), Out.labs(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Ex.v{5n}}, {==},
        (cell.put.labs(t, es, n, cd), (ins.code.labs(d, 1n+n, r), {==})))
    case Nt.Ins.call{+u, +es, +d}:
      +cd = Cd.Ins.code(d, 1n+n, r)
      +rf : Cd.Ref = Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}
      Li.lin([Out.labs(Cd.Call.put(es, rf, n, 0n, n, cd)), Out.labs(cd), Exps.labs(es), Ins.labs(d), Out.labs(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}, {==},
        (call.put.labs(es, rf, n, 0n, n, cd), (ins.code.labs(d, 1n+n, r), {==})))
    case Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +rx = Cd.Exp.ref(x, True{}, n)
      +ry = Cd.Exp.ref(y, ok, u)
      +q = Cd.Ins.code(d, 1n+n, r)
      +p0 = Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q)
      +t0 = Cd.Test(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q), p0)
      +rf : Cd.Ref = Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{f}}, Cd.Word32.k{0}}
      +m = Cd.Call.put(es, rf, n, 0n, n, t0)
      +gm = Cd.Go(Cd.Out.count(q), m)
      +h = Cd.Exp.put(a, n, n, gm)
      +ss = Cd.Test.steps(o, rx, ry)
      +st = Cd.Steps.put(ss, Cd.Out.count(h), Cd.Out.count(m), h)
      +ny = Cd.Exp.need(y, ok, u, st)
      +et0 : {Out.labs(t0) == Out.labs(q) : Nat} =
        Equal.trans(Nat, Out.labs(t0), Out.labs(p0), Out.labs(q),
          test.labs(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q), p0),
          put.labs(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q))
      +hm0 : {Nat.is_le(Out.labs(m), Nat.add(Exps.labs(es), Out.labs(q))) == True{} : Bool} =
        %et0 : {Nat.is_le(Out.labs(m), Nat.add(Exps.labs(es), _)) == True{} : Bool}
        call.put.labs(es, rf, n, 0n, n, t0)
      +hh0 : {Nat.is_le(Out.labs(h), Nat.add(Exp.labs(a), Out.labs(m))) == True{} : Bool} =
        %go.labs(Cd.Out.count(q), m) : {Nat.is_le(Out.labs(h), Nat.add(Exp.labs(a), _)) == True{} : Bool}
        exp.put.labs(a, n, n, gm)
      +hss : {Nat.is_le(Steps.labs(ss), Nat.add(Test.labs(o), Nat.add(Nat.add(Exp.ref.labs(x), Exp.ref.labs(x)), Exp.ref.labs(y)))) == True{} : Bool} =
        %exp.ref.labs(x, True{}, n) :
          {Nat.is_le(Steps.labs(ss), Nat.add(Test.labs(o), Nat.add(Nat.add(_, _), Exp.ref.labs(y)))) == True{} : Bool}
        %exp.ref.labs(y, ok, u) :
          {Nat.is_le(Steps.labs(ss), Nat.add(Test.labs(o), Nat.add(Nat.add(Ref.labs(rx), Ref.labs(rx)), _))) == True{} : Bool}
        test.steps.labs(o, rx, ry)
      +hst : {Nat.is_le(Out.labs(st), Nat.add(Steps.labs(ss), Out.labs(h))) == True{} : Bool} =
        %Equal.sym(Nat, Out.labs(st), Nat.add(Steps.labs(ss), Out.labs(h)), steps.put.labs(ss, Cd.Out.count(h), Cd.Out.count(m), h)) :
          {Nat.is_le(_, Nat.add(Steps.labs(ss), Out.labs(h))) == True{} : Bool}
        K.le.refl(Nat.add(Steps.labs(ss), Out.labs(h)))
      +hh : {Nat.is_le(Out.labs(h), Nat.add(Exp.labs(a), Nat.add(Exps.labs(es), Nat.add(Ins.labs(d), Out.labs(r))))) == True{} : Bool} =
        Li.lin([Out.labs(h), Out.labs(m), Out.labs(q), Exp.labs(a), Exps.labs(es), Ins.labs(d), Out.labs(r)],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}},
           Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{2n}}},
           Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}],
          Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}},
          {==}, (hh0, (hm0, (ins.code.labs(d, 1n+n, r), {==}))))
      +bh = Nat.add(Exp.labs(a), Nat.add(Exps.labs(es), Nat.add(Ins.labs(d), Out.labs(r))))
      +hst2 : {Nat.is_le(Out.labs(st), Nat.add(Test.labs(o), Nat.add(Nat.add(Nat.add(Exp.ref.labs(x), Exp.ref.labs(x)), Exp.ref.labs(y)), bh))) == True{} : Bool} =
        Li.lin([Out.labs(st), Steps.labs(ss), Out.labs(h), Test.labs(o), Exp.ref.labs(x), Exp.ref.labs(y), bh],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}},
           Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{4n}}, Li.Ex.v{5n}}}},
           Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{6n}}],
          Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{4n}}, Li.Ex.v{5n}}, Li.Ex.v{6n}}},
          {==}, (hst, (hss, (hh, {==}))))
      Li.lin([Out.labs(Cd.Exp.need(x, True{}, n, ny)), Out.labs(ny), Out.labs(st), Test.labs(o), Exp.ref.labs(x), Exp.ref.labs(y), Exp.labs(x), Exp.labs(y), Exp.labs(a), Exps.labs(es), Ins.labs(d), Out.labs(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{4n}}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.add{Li.Ex.v{10n}, Li.Ex.v{11n}}}}}}}],
        Li.Ex.v{0n},
        Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{4n}}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.v{10n}}}}}}}, Li.Ex.v{11n}},
        {==}, (exp.need.labs(x, True{}, n, ny), (exp.need.labs(y, ok, u, st), (hst2, {==}))))
    case Nt.Ins.store{+a, +i, +e, +d}:
      +u = Cd.Exp.next(a, False{}, n)
      +cd = Cd.Ins.code(d, n, r)
      +p = Cd.Put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, n), Cd.Exp.ref(e, True{}, u), i, cd)
      +ne = Cd.Exp.need(e, True{}, u, p)
      +ep : {Out.labs(p) == Nat.add(Nat.add(Exp.ref.labs(a), Exp.ref.labs(e)), Out.labs(cd)) : Nat} =
        %exp.ref.labs(a, False{}, n) :
          {Out.labs(p) == Nat.add(Nat.add(_, Exp.ref.labs(e)), Out.labs(cd)) : Nat}
        %exp.ref.labs(e, True{}, u) :
          {Out.labs(p) == Nat.add(Nat.add(Ref.labs(Cd.Exp.ref(a, False{}, n)), _), Out.labs(cd)) : Nat}
        put.labs(Ma.Op.store{}, Cd.Exp.ref(a, False{}, n), Cd.Exp.ref(e, True{}, u), i, cd)
      +hp : {Nat.is_le(Out.labs(p), Nat.add(Nat.add(Exp.ref.labs(a), Exp.ref.labs(e)), Out.labs(cd))) == True{} : Bool} =
        %Equal.sym(Nat, Out.labs(p), Nat.add(Nat.add(Exp.ref.labs(a), Exp.ref.labs(e)), Out.labs(cd)), ep) :
          {Nat.is_le(_, Nat.add(Nat.add(Exp.ref.labs(a), Exp.ref.labs(e)), Out.labs(cd))) == True{} : Bool}
        K.le.refl(Nat.add(Nat.add(Exp.ref.labs(a), Exp.ref.labs(e)), Out.labs(cd)))
      Li.lin([Out.labs(Cd.Exp.need(a, False{}, n, ne)), Out.labs(ne), Out.labs(p), Out.labs(cd), Exp.labs(a), Exp.ref.labs(a), Exp.labs(e), Exp.ref.labs(e), Ins.labs(d), Out.labs(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{7n}}, Li.Ex.v{3n}}},
         Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{9n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}, Li.Ex.v{8n}}}, Li.Ex.v{9n}},
        {==}, (exp.need.labs(a, False{}, n, ne), (exp.need.labs(e, True{}, u, p), (hp, (ins.code.labs(d, n, r), {==})))))
    case Nt.Ins.set{+i, +e, +d}:
      +cd = Cd.Ins.code(d, n, r)
      +p = Cd.Reg.put(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, n), cd)
      +ep : {Out.labs(p) == Nat.add(Exp.ref.labs(e), Out.labs(cd)) : Nat} =
        %exp.ref.labs(e, True{}, n) :
          {Out.labs(p) == Nat.add(_, Out.labs(cd)) : Nat}
        reg.put.labs(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, n), cd)
      +hp : {Nat.is_le(Out.labs(p), Nat.add(Exp.ref.labs(e), Out.labs(cd))) == True{} : Bool} =
        %Equal.sym(Nat, Out.labs(p), Nat.add(Exp.ref.labs(e), Out.labs(cd)), ep) :
          {Nat.is_le(_, Nat.add(Exp.ref.labs(e), Out.labs(cd))) == True{} : Bool}
        K.le.refl(Nat.add(Exp.ref.labs(e), Out.labs(cd)))
      Li.lin([Out.labs(Cd.Exp.need(e, True{}, n, p)), Out.labs(p), Out.labs(cd), Exp.labs(e), Exp.ref.labs(e), Ins.labs(d), Out.labs(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.v{5n}}, Li.Ex.v{6n}},
        {==}, (exp.need.labs(e, True{}, n, p), (hp, (ins.code.labs(d, n, r), {==}))))
    case Nt.Ins.put{+a, +x, +e, +d}:
      +u = Cd.Exp.next(a, True{}, n)
      +ok = Cd.Exp.ok2(a, True{}, n)
      +cd = Cd.Ins.code(d, n, r)
      +p1 = Cd.Put(Ma.Op.put{}, Cd.Ref.local{n}, Cd.Exp.ref(e, True{}, 1n+n), 0n, cd)
      +ne = Cd.Exp.need(e, True{}, 1n+n, p1)
      +g1 = Cd.Give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(x, ok, u), n, ne)
      +nx = Cd.Exp.need(x, ok, u, g1)
      +ep1 : {Out.labs(p1) == Nat.add(Exp.ref.labs(e), Out.labs(cd)) : Nat} =
        %exp.ref.labs(e, True{}, 1n+n) :
          {Out.labs(p1) == Nat.add(_, Out.labs(cd)) : Nat}
        put.labs(Ma.Op.put{}, Cd.Ref.local{n}, Cd.Exp.ref(e, True{}, 1n+n), 0n, cd)
      +hp1 : {Nat.is_le(Out.labs(p1), Nat.add(Exp.ref.labs(e), Out.labs(cd))) == True{} : Bool} =
        %Equal.sym(Nat, Out.labs(p1), Nat.add(Exp.ref.labs(e), Out.labs(cd)), ep1) :
          {Nat.is_le(_, Nat.add(Exp.ref.labs(e), Out.labs(cd))) == True{} : Bool}
        K.le.refl(Nat.add(Exp.ref.labs(e), Out.labs(cd)))
      +hne : {Nat.is_le(Out.labs(ne), Nat.add(Exp.arg.labs(e), Nat.add(Ins.labs(d), Out.labs(r)))) == True{} : Bool} =
        Li.lin([Out.labs(ne), Out.labs(p1), Out.labs(cd), Exp.labs(e), Exp.ref.labs(e), Ins.labs(d), Out.labs(r)],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}},
           Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{2n}}},
           Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}],
          Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}},
          {==}, (exp.need.labs(e, True{}, 1n+n, p1), (hp1, (ins.code.labs(d, n, r), {==}))))
      +eg1 : {Out.labs(g1) == Nat.add(Nat.add(Exp.ref.labs(a), Exp.ref.labs(x)), Out.labs(ne)) : Nat} =
        %exp.ref.labs(a, True{}, n) :
          {Out.labs(g1) == Nat.add(Nat.add(_, Exp.ref.labs(x)), Out.labs(ne)) : Nat}
        %exp.ref.labs(x, ok, u) :
          {Out.labs(g1) == Nat.add(Nat.add(Ref.labs(Cd.Exp.ref(a, True{}, n)), _), Out.labs(ne)) : Nat}
        give.labs(Ma.Op.add{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(x, ok, u), n, ne)
      +hg1 : {Nat.is_le(Out.labs(g1), Nat.add(Nat.add(Exp.ref.labs(a), Exp.ref.labs(x)), Out.labs(ne))) == True{} : Bool} =
        %Equal.sym(Nat, Out.labs(g1), Nat.add(Nat.add(Exp.ref.labs(a), Exp.ref.labs(x)), Out.labs(ne)), eg1) :
          {Nat.is_le(_, Nat.add(Nat.add(Exp.ref.labs(a), Exp.ref.labs(x)), Out.labs(ne))) == True{} : Bool}
        K.le.refl(Nat.add(Nat.add(Exp.ref.labs(a), Exp.ref.labs(x)), Out.labs(ne)))
      Li.lin([Out.labs(Cd.Exp.need(a, True{}, n, nx)), Out.labs(nx), Out.labs(g1), Out.labs(ne), Exp.labs(a), Exp.ref.labs(a), Exp.labs(x), Exp.ref.labs(x), Exp.arg.labs(e), Ins.labs(d), Out.labs(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{7n}}, Li.Ex.v{3n}}},
         Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.v{10n}}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{9n}}}}, Li.Ex.v{10n}},
        {==}, (exp.need.labs(a, True{}, n, nx), (exp.need.labs(x, ok, u, g1), (hg1, (hne, {==})))))
    case Nt.Ins.grow{+e, +d}:
      +cd = Cd.Ins.code(d, 1n+n, r)
      +gr = Cd.Grow.put(1, Cd.Exp.ref(e, False{}, n), n, 1n+n, cd)
      +egr : {Out.labs(gr) == Nat.add(Nat.add(Exp.ref.labs(e), Exp.ref.labs(e)), Out.labs(cd)) : Nat} =
        %exp.ref.labs(e, False{}, n) :
          {Out.labs(gr) == Nat.add(Nat.add(_, _), Out.labs(cd)) : Nat}
        grow.put.labs(1, Cd.Exp.ref(e, False{}, n), n, 1n+n, cd)
      +hgr : {Nat.is_le(Out.labs(gr), Nat.add(Nat.add(Exp.ref.labs(e), Exp.ref.labs(e)), Out.labs(cd))) == True{} : Bool} =
        %Equal.sym(Nat, Out.labs(gr), Nat.add(Nat.add(Exp.ref.labs(e), Exp.ref.labs(e)), Out.labs(cd)), egr) :
          {Nat.is_le(_, Nat.add(Nat.add(Exp.ref.labs(e), Exp.ref.labs(e)), Out.labs(cd))) == True{} : Bool}
        K.le.refl(Nat.add(Nat.add(Exp.ref.labs(e), Exp.ref.labs(e)), Out.labs(cd)))
      Li.lin([Out.labs(Cd.Exp.need(e, False{}, n, gr)), Out.labs(gr), Out.labs(cd), Exp.labs(e), Exp.ref.labs(e), Ins.labs(d), Out.labs(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{4n}}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{4n}}, Li.Ex.v{5n}}}, Li.Ex.v{6n}},
        {==}, (exp.need.labs(e, False{}, n, gr), (hgr, (ins.code.labs(d, 1n+n, r), {==}))))
    case Nt.Ins.flat_get{+e, +d}:
      +cd = Cd.Ins.code(d, 1n+n, r)
      +p = Cd.Give(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, n, cd)
      +ep : {Out.labs(p) == Nat.add(Nat.add(Exp.ref.labs(e), 0n), Out.labs(cd)) : Nat} =
        %exp.ref.labs(e, True{}, n) :
          {Out.labs(p) == Nat.add(Nat.add(_, 0n), Out.labs(cd)) : Nat}
        give.labs(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, n, cd)
      +hp : {Nat.is_le(Out.labs(p), Nat.add(Exp.ref.labs(e), Out.labs(cd))) == True{} : Bool} =
        %Equal.sym(Nat, Out.labs(p), Nat.add(Nat.add(Exp.ref.labs(e), 0n), Out.labs(cd)), ep) :
          {Nat.is_le(_, Nat.add(Exp.ref.labs(e), Out.labs(cd))) == True{} : Bool}
        Li.lin([Exp.ref.labs(e), Out.labs(cd)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, {==})
      Li.lin([Out.labs(Cd.Exp.need(e, True{}, n, p)), Out.labs(p), Out.labs(cd), Exp.labs(e), Exp.ref.labs(e), Ins.labs(d), Out.labs(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.v{5n}}, Li.Ex.v{6n}},
        {==}, (exp.need.labs(e, True{}, n, p), (hp, (ins.code.labs(d, 1n+n, r), {==}))))
    case Nt.Ins.flat_set{+a, +e, +d}:
      +u = Cd.Exp.next(a, True{}, n)
      +ok = Cd.Exp.ok2(a, True{}, n)
      +cd = Cd.Ins.code(d, n, r)
      +p = Cd.Put(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(e, ok, u), 0n, cd)
      +ne = Cd.Exp.need(e, ok, u, p)
      +ep : {Out.labs(p) == Nat.add(Nat.add(Exp.ref.labs(a), Exp.ref.labs(e)), Out.labs(cd)) : Nat} =
        %exp.ref.labs(a, True{}, n) :
          {Out.labs(p) == Nat.add(Nat.add(_, Exp.ref.labs(e)), Out.labs(cd)) : Nat}
        %exp.ref.labs(e, ok, u) :
          {Out.labs(p) == Nat.add(Nat.add(Ref.labs(Cd.Exp.ref(a, True{}, n)), _), Out.labs(cd)) : Nat}
        put.labs(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(e, ok, u), 0n, cd)
      +hp : {Nat.is_le(Out.labs(p), Nat.add(Nat.add(Exp.ref.labs(a), Exp.ref.labs(e)), Out.labs(cd))) == True{} : Bool} =
        %Equal.sym(Nat, Out.labs(p), Nat.add(Nat.add(Exp.ref.labs(a), Exp.ref.labs(e)), Out.labs(cd)), ep) :
          {Nat.is_le(_, Nat.add(Nat.add(Exp.ref.labs(a), Exp.ref.labs(e)), Out.labs(cd))) == True{} : Bool}
        K.le.refl(Nat.add(Nat.add(Exp.ref.labs(a), Exp.ref.labs(e)), Out.labs(cd)))
      Li.lin([Out.labs(Cd.Exp.need(a, True{}, n, ne)), Out.labs(ne), Out.labs(p), Out.labs(cd), Exp.labs(a), Exp.ref.labs(a), Exp.labs(e), Exp.ref.labs(e), Ins.labs(d), Out.labs(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{7n}}, Li.Ex.v{3n}}},
         Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{9n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}, Li.Ex.v{8n}}}, Li.Ex.v{9n}},
        {==}, (exp.need.labs(a, True{}, n, ne), (exp.need.labs(e, ok, u, p), (hp, (ins.code.labs(d, n, r), {==})))))
    case Nt.Ins.flat_grow{+e, +d}:
      +cd = Cd.Ins.code(d, 1n+n, r)
      +gr = Cd.Grow.put(2, Cd.Exp.ref(e, False{}, n), n, 1n+n, cd)
      +egr : {Out.labs(gr) == Nat.add(Nat.add(Exp.ref.labs(e), Exp.ref.labs(e)), Out.labs(cd)) : Nat} =
        %exp.ref.labs(e, False{}, n) :
          {Out.labs(gr) == Nat.add(Nat.add(_, _), Out.labs(cd)) : Nat}
        grow.put.labs(2, Cd.Exp.ref(e, False{}, n), n, 1n+n, cd)
      +hgr : {Nat.is_le(Out.labs(gr), Nat.add(Nat.add(Exp.ref.labs(e), Exp.ref.labs(e)), Out.labs(cd))) == True{} : Bool} =
        %Equal.sym(Nat, Out.labs(gr), Nat.add(Nat.add(Exp.ref.labs(e), Exp.ref.labs(e)), Out.labs(cd)), egr) :
          {Nat.is_le(_, Nat.add(Nat.add(Exp.ref.labs(e), Exp.ref.labs(e)), Out.labs(cd))) == True{} : Bool}
        K.le.refl(Nat.add(Nat.add(Exp.ref.labs(e), Exp.ref.labs(e)), Out.labs(cd)))
      Li.lin([Out.labs(Cd.Exp.need(e, False{}, n, gr)), Out.labs(gr), Out.labs(cd), Exp.labs(e), Exp.ref.labs(e), Ins.labs(d), Out.labs(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{4n}}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{4n}}, Li.Ex.v{5n}}}, Li.Ex.v{6n}},
        {==}, (exp.need.labs(e, False{}, n, gr), (hgr, (ins.code.labs(d, 1n+n, r), {==}))))
    case Nt.Ins.jump{+f, +es}:
      jump.put.labs(es, Cd.Word32.fn{f}, 0n, n, r)
    case Nt.Ins.goto{+e, +es}:
      Li.lin([Out.labs(Cd.Goto.put(es, e, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Exp, es))}, 0n, n, r)), Exp.arg.labs(e), Exps.labs(es), Out.labs(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.v{3n}},
        {==}, (goto.put.labs(es, e, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Exp, es))}, 0n, n, r), {==}))
    case Nt.Ins.ret{+e}:
      +p = Cd.Put(Ma.Op.return{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0n, r)
      +ep : {Out.labs(p) == Nat.add(Nat.add(Exp.ref.labs(e), 0n), Out.labs(r)) : Nat} =
        %exp.ref.labs(e, True{}, n) :
          {Out.labs(p) == Nat.add(Nat.add(_, 0n), Out.labs(r)) : Nat}
        put.labs(Ma.Op.return{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0n, r)
      +hp : {Nat.is_le(Out.labs(p), Nat.add(Exp.ref.labs(e), Out.labs(r))) == True{} : Bool} =
        %Equal.sym(Nat, Out.labs(p), Nat.add(Nat.add(Exp.ref.labs(e), 0n), Out.labs(r)), ep) :
          {Nat.is_le(_, Nat.add(Exp.ref.labs(e), Out.labs(r))) == True{} : Bool}
        Li.lin([Exp.ref.labs(e), Out.labs(r)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, {==})
      Li.lin([Out.labs(Cd.Exp.need(e, True{}, n, p)), Out.labs(p), Exp.labs(e), Exp.ref.labs(e), Out.labs(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.v{4n}},
        {==}, (exp.need.labs(e, True{}, n, p), (hp, {==})))
    case Nt.Ins.trap{}:
      %Equal.sym(Nat, Out.labs(Cd.Host.put(6, Cd.Ref.any{}, Cd.Ref.any{}, r)), Out.labs(r),
        host.put.labs(6, Cd.Ref.any{}, Cd.Ref.any{}, r)) :
        {Nat.is_le(_, Out.labs(r)) == True{} : Bool}
      K.le.refl(Out.labs(r))

# Function lists and runtime bound
# --------------------------------

def fun.labs.le(f: Nt.Fun) -> {Nat.is_le(Body.labs(Cd.Fun.body(f)), Fun.labs(f)) == True{} : Bool}:
  match f:
    case Nt.Fun{+g, +n, +c}:
      +o = Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}})
      %Equal.sym(Nat, Body.labs(Cd.Out.body(o, g, n)), Out.labs(o), out.body.labs(o, g, n)) :
        {Nat.is_le(_, Ins.labs(c)) == True{} : Bool}
      %K.add.zero(Ins.labs(c)) : {Nat.is_le(Out.labs(o), _) == True{} : Bool}
      ins.code.labs(c, n, Cd.Out{0, n, Nil{}})

def funs.labs.le(fs: List<&2, Nt.Fun>) ->
  {Nat.is_le(Bodies.labs(Ls.Funs.bodies(fs, Nil{})), Funs.labs(fs)) == True{} : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      %Equal.sym(Nat, Bodies.labs(Con{Cd.Fun.body(f), Ls.Funs.bodies(rest, Nil{})}),
        Nat.add(Body.labs(Cd.Fun.body(f)), Bodies.labs(Ls.Funs.bodies(rest, Nil{}))),
        bodies.labs.con(Cd.Fun.body(f), Ls.Funs.bodies(rest, Nil{}))) :
        {Nat.is_le(_, Nat.add(Fun.labs(f), Funs.labs(rest))) == True{} : Bool}
      Li.lin([Body.labs(Cd.Fun.body(f)), Bodies.labs(Ls.Funs.bodies(rest, Nil{})), Fun.labs(f), Funs.labs(rest)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{3n}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, {==},
        (fun.labs.le(f), (funs.labs.le(rest), {==})))

def rt.labs.bound(+y: Rt.Layout) ->
  {Nat.is_le(Funs.labs(Rt.Runtime.funs.of(y)), 2000n) == True{} : Bool}:
  {==}

def rt.labs.le(+y: Rt.Layout) ->
  {Nat.is_le(Bodies.labs(Ls.Funs.bodies(Rt.Runtime.funs.of(y), Nil{})), 2000n) == True{} : Bool}:
  K.le.trans(Bodies.labs(Ls.Funs.bodies(Rt.Runtime.funs.of(y), Nil{})), Funs.labs(Rt.Runtime.funs.of(y)), 2000n,
    funs.labs.le(Rt.Runtime.funs.of(y)), rt.labs.bound(y))
