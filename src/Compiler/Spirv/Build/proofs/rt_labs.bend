# SPIR-V Build: linear O(size) label-count bound for runtime functions
# =====================================================================
#
# Proves Nat.is_le(Bodies.labs(Ls.Funs.bodies(fs, Nil{})), Funs.labs(fs)) == True{}
# structurally on Nt.Exp / Nt.Ins without expanding Cd.Ins.code's duplicated branch
# continuations, and derives rt.labs.le(y) in milliseconds by {==} on Funs.labs.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../Native/impl.bend as Nt
import ../../../../Shared/proofs/lin.bend as L
import ../../../Runtime/impl.bend as Rt
import ../../Machine/impl.bend as Ma
import ../../Code/impl.bend as Cd
import ../../Link/spec.bend as Ls
import ../../../../Shared/proofs/split.bend as By
import ../../Link/proofs/terms.bend as Te
import ./terms.bend as Te2

# Raw label-occurrence counts on SPIR-V Code
# ------------------------------------------

def p.P() -> L.E:
  L.P{L.P{L.V{4n}, L.V{4n}}, L.V{5n}}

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

def add.labs6(+x: Cd.Ref) -> Nat:
  Nat.add(Ref.labs(x), Ref.labs(x))


def add.labs4(x: Cd.Ref, y: Cd.Ref) -> Nat:
  Nat.add(Ref.labs(x), Ref.labs(y))


def Mode.labs(m: Cd.Mode) -> Nat:
  match m:
    case Cd.Mode{_, _, _, ks}:
      Ws.labs(ks)

def Instr.labs(i: Cd.Instr) -> Nat:
  match i:
    case Cd.Instr{_, x, y, _, d}:
      Nat.add(W32.labs(d), add.labs4(x, y))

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
      add.labs4(x, y)
    case Cd.Step.hit{_, x, y}:
      add.labs4(x, y)

def Steps.labs(ss: List<&2, Cd.Step>) -> Nat:
  match ss:
    case Nil{}:
      0n
    case Con{st, rest}:
      Nat.add(Step.labs(st), Steps.labs(rest))

def Calc.labs(c: Cd.Calc) -> Nat:
  match c:
    case Cd.Calc{_, x, y}:
      add.labs4(x, y)
    case Cd.Calc.two{_, x, y, _, z}:
      Nat.add(Ref.labs(x), add.labs4(y, z))

# Exact label counts from Body down to Out
# ----------------------------------------

def bodies.labs.con(b: Cd.Body, +rest: List<&2, Cd.Body>) ->
  {Bodies.labs(Con{b, rest}) == Nat.add(Body.labs(b), Bodies.labs(rest)) : Nat}:
  match b:
    case Cd.Body{_, _, _, _}:
      {==}

def ws.labs.app(a: List<&2, Cd.Word32>, +b: List<&2, Cd.Word32>) ->
  {Ws.labs(Te2.append.of4(a, b)) == Nat.add(Ws.labs(a), Ws.labs(b)) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{+w, +rest}:
      -t1 = Nat.add(W32.labs(w), Ws.labs(Te2.append.of4(rest, b)))
      %Equal.sym(Nat, Nat.add(Nat.add(W32.labs(w), Ws.labs(rest)), Ws.labs(b)),
          Nat.add(W32.labs(w), Nat.add(Ws.labs(rest), Ws.labs(b))), K.add.assoc(W32.labs(w), Ws.labs(rest), Ws.labs(b))) : {t1 == _ : Nat}
      %ws.labs.app(rest, b) : {t1 == Nat.add(W32.labs(w), _) : Nat}
      {==}

def ws.labs.rev(a: List<&2, Cd.Word32>, +acc: List<&2, Cd.Word32>) ->
  {Ws.labs(Te2.go.of2(a, acc)) == Nat.add(Ws.labs(a), Ws.labs(acc)) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{+w, +rest}:
      %L.eq([W32.labs(w), Ws.labs(rest), Ws.labs(acc)], [], L.p.V8(), L.p.P3(), {==}) : {Ws.labs(List.reverse.go(&2, Cd.Word32, rest, Con{w, acc})) == _ : Nat}
      ws.labs.rev(rest, Con{w, acc})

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

def instrs.words.labs(ins: List<&2, Cd.Instr>, +at: U32, +ks: List<&2, Cd.Word32>) ->
  {Ws.labs(Cd.Instrs.words(ins, at, ks)) == Nat.add(Instrs.labs(ins), Ws.labs(ks)) : Nat}:
  match ins:
    case Nil{}:
      %K.add.zero(Ws.labs(ks)) : {Ws.labs(Te2.go.of2(ks, ins)) == _ : Nat}
      ws.labs.rev(ks, ins)
    case Con{Cd.Instr{+o, +x, +y, +e, +d}, +rest}:
      +m = Cd.Ref.mode(x, at)
      +a2 = U32.add(at, Cd.Mode.size(m))
      +l = Cd.Ref.mode(y, a2)
      +mw = Te2.words.words(m, l)
      +ks2 = Te2.go.of2(mw, ks)
      +at2 = Te2.sub.of2(a2, l)
      -t1 = Cd.Instrs.words(rest, at2, ks2)
      -t2 = Cd.Modes.instr(m, l, Ma.Op.number(o), e, d, t1)
      +emw : {Ws.labs(mw) == add.labs4(x, y) : Nat} =
        %ref.mode.labs(x, at) : {Ws.labs(mw) == Nat.add(_, Ref.labs(y)) : Nat}
        %ref.mode.labs(y, a2) : {Ws.labs(mw) == Nat.add(Mode.labs(m), _) : Nat}
        %K.add.zero(Mode.labs(l)) : {Ws.labs(mw) == Nat.add(Mode.labs(m), _) : Nat}
        %mode.words.labs(l, Nil{}) : {Ws.labs(mw) == Nat.add(Mode.labs(m), _) : Nat}
        mode.words.labs(m, Cd.Mode.words(l, Nil{}))
      +eks2 : {Ws.labs(ks2) == Nat.add(add.labs4(x, y), Ws.labs(ks)) : Nat} =
        %emw : {Ws.labs(ks2) == Nat.add(_, Ws.labs(ks)) : Nat}
        ws.labs.rev(mw, ks)
      +erest : {Ws.labs(t1) == Nat.add(Instrs.labs(rest), Nat.add(add.labs4(x, y), Ws.labs(ks))) : Nat} =
        %eks2 : {Ws.labs(t1) == Nat.add(Instrs.labs(rest), _) : Nat}
        instrs.words.labs(rest, at2, ks2)
      %L.eq([W32.labs(d), Ref.labs(x), Ref.labs(y), Instrs.labs(rest), Ws.labs(ks)], [], L.P{L.V{0n}, L.P{L.V{3n}, L.P{L.P{L.V{1n}, L.V{2n}}, L.V{4n}}}}, L.P{L.P{L.p.V(), L.V{3n}}, L.V{4n}}, {==}) : {Ws.labs(t2) == _ : Nat}
      %erest : {Ws.labs(t2) == Nat.add(W32.labs(d), _) : Nat}
      {\{Cd.Mode: _ => _ => _ => _ => \{Cd.Mode: _ => _ => _ => _ => {==}; \{}}; \{}} : @x2: Cd.Mode -> @y2: Cd.Mode -> {Ws.labs(Cd.Modes.instr(x2, y2, Ma.Op.number(o), e, d, t1)) == Nat.add(W32.labs(d), Ws.labs(t1)) : Nat}}(m, l)

def out.body.labs(o: Cd.Out, +f: Nt.Fn, +k: Nat) -> {Body.labs(Cd.Out.body(o, f, k)) == Out.labs(o) : Nat}:
  match o:
    case Cd.Out{+n, _, +xs}:
      %K.add.zero(Instrs.labs(xs)) : {Ws.labs(Cd.Instrs.words(xs, U32.shln(n, 2n), Nil{})) == _ : Nat}
      instrs.words.labs(xs, U32.shln(n, 2n), Nil{})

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
  {Out.labs(Cd.Put(o, x, y, d, r)) == Nat.add(add.labs4(x, y), Out.labs(r)) : Nat}:
  out.ins.labs(r, Te2.Instr.k(o, x, y, d))

def give.labs(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out) ->
  {Out.labs(Cd.Give(o, x, y, d, r)) == Nat.add(add.labs4(x, y), Out.labs(r)) : Nat}:
  %put.labs(o, x, y, d, r) : {Out.labs(Cd.Out.uses(Cd.Put(o, x, y, d, r), d)) == _ : Nat}
  out.uses.labs(Cd.Put(o, x, y, d, r), d)

def test.labs(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +k: U32, +r: Cd.Out) ->
  {Out.labs(Cd.Test(o, x, y, k, r)) == Nat.add(add.labs4(x, y), Out.labs(r)) : Nat}:
  out.ins.labs(r, Cd.Instr{o, x, y, 0, Cd.Far(k, r)})

def go.labs(+k: U32, +r: Cd.Out) -> {Out.labs(Cd.Go(k, r)) == Out.labs(r) : Nat}:
  out.ins.labs(r, Te2.Instr.go(k, r))

def last.labs(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +i: Nat, +d: Cd.Word32, +r: Cd.Out) ->
  {Out.labs(Cd.Last(o, x, y, i, d, r)) == Nat.add(Nat.add(W32.labs(d), add.labs4(x, y)), Out.labs(r)) : Nat}:
  out.ins.labs(r, Cd.Instr{o, x, y, U32.from_nat(i), d})

def host.put.labs(+s: U32, +x: Cd.Ref, +y: Cd.Ref, +r: Cd.Out) ->
  {Out.labs(Cd.Host.put(s, x, y, r)) == Nat.add(add.labs4(x, y), Out.labs(r)) : Nat}:
  out.ins.labs(r, Cd.Instr{Ma.Op.host{}, x, y, 0, Cd.Word32.k{s}})

def reg.put.labs(+i: U32, +x: Cd.Ref, +r: Cd.Out) ->
  {Out.labs(Cd.Reg.put(i, x, r)) == Nat.add(Ref.labs(x), Out.labs(r)) : Nat}:
  %K.add.zero(Ref.labs(x)) : {Out.labs(Cd.Reg.put(i, x, r)) == Nat.add(_, Out.labs(r)) : Nat}
  out.ins.labs(r, Cd.Instr{Ma.Op.set{}, x, Cd.Ref.any{}, 0, Cd.Word32.k{i}})

def steps.join.labs(a: List<&2, Cd.Step>, +b: List<&2, Cd.Step>) ->
  {Steps.labs(Cd.Steps.join(a, b)) == Nat.add(Steps.labs(a), Steps.labs(b)) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{+st, +rest}:
      -t1 = Nat.add(Step.labs(st), Steps.labs(Cd.Steps.join(rest, b)))
      %Equal.sym(Nat, Nat.add(Nat.add(Step.labs(st), Steps.labs(rest)), Steps.labs(b)),
          Nat.add(Step.labs(st), Nat.add(Steps.labs(rest), Steps.labs(b))), K.add.assoc(Step.labs(st), Steps.labs(rest), Steps.labs(b))) : {t1 == _ : Nat}
      %steps.join.labs(rest, b) : {t1 == Nat.add(Step.labs(st), _) : Nat}
      {==}

def steps.put.labs(ss: List<&2, Cd.Step>, +h: U32, +k: U32, +r: Cd.Out) ->
  {Out.labs(Cd.Steps.put(ss, h, k, r)) == Nat.add(Steps.labs(ss), Out.labs(r)) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{Cd.Step.need{+o, +x, +y}, +rest}:
      +t1 = Cd.Steps.put(rest, h, k, r)
      %Equal.sym(Nat, Nat.add(Nat.add(add.labs4(x, y), Steps.labs(rest)), Out.labs(r)),
            Nat.add(add.labs4(x, y), Nat.add(Steps.labs(rest), Out.labs(r))),
            K.add.assoc(add.labs4(x, y), Steps.labs(rest), Out.labs(r))) : {Out.labs(Cd.Test(o, x, y, k, t1)) == _ : Nat}
      %steps.put.labs(rest, h, k, r) : {Out.labs(Cd.Test(o, x, y, k, t1)) == Nat.add(add.labs4(x, y), _) : Nat}
      test.labs(o, x, y, k, t1)
    case Con{Cd.Step.hit{+o, +x, +y}, +rest}:
      -t2 = Cd.Test(Ma.Op.no{o}, x, y, h, Cd.Steps.put(rest, h, k, r))
      %Equal.sym(Nat, Nat.add(Nat.add(add.labs4(x, y), Steps.labs(rest)), Out.labs(r)),
            Nat.add(add.labs4(x, y), Nat.add(Steps.labs(rest), Out.labs(r))),
            K.add.assoc(add.labs4(x, y), Steps.labs(rest), Out.labs(r))) : {Out.labs(t2) == _ : Nat}
      %steps.put.labs(rest, h, k, r) : {Out.labs(t2) == Nat.add(add.labs4(x, y), _) : Nat}
      test.labs(Ma.Op.no{o}, x, y, h, Cd.Steps.put(rest, h, k, r))

def calc.put.labs(c: Cd.Calc, +d: Nat, +r: Cd.Out) ->
  {Out.labs(Cd.Calc.put(c, d, r)) == Nat.add(Calc.labs(c), Out.labs(r)) : Nat}:
  match c:
    case Cd.Calc{+o, +x, +y}:
      give.labs(o, x, y, d, r)
    case Cd.Calc.two{+o, +x, +y, +p, +z}:
      +o1 = Cd.Give(p, Cd.Ref.local{d}, z, d, r)
      +e1 : {Out.labs(o1) == Nat.add(Ref.labs(z), Out.labs(r)) : Nat} = give.labs(p, Cd.Ref.local{d}, z, d, r)
      %L.eq([Ref.labs(x), Ref.labs(y), Ref.labs(z), Out.labs(r)], [], L.p.P11(), L.P{L.p.V(), L.V{3n}}, {==}) : {Out.labs(Cd.Give(o, x, y, d, o1)) == _ : Nat}
      %e1 : {Out.labs(Cd.Give(o, x, y, d, o1)) == Nat.add(add.labs4(x, y), _) : Nat}
      give.labs(o, x, y, d, o1)

def grow.put.labs(+b: U32, +x: Cd.Ref, +d: Nat, +t: Nat, +r: Cd.Out) ->
  {Out.labs(Cd.Grow.put(b, x, d, t, r)) == Nat.add(add.labs6(x), Out.labs(r)) : Nat}:
  +t2 = Cd.Const(65536, 0)
  +p = U32.add(14, U32.shln(b, 1n))
  +q = U32.inc(p)
  +l = Cd.Local(t)
  +no = Cd.Give(Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, d, r)
  +t3 = Cd.Go(Cd.Out.count(r), no)
  +yes = Cd.Give(Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, Cd.Reg.put(p, l, t3))
  +n = Cd.Out.count(no)
  +t1 = Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n, yes)
  +ask = Cd.Host.put(Cd.Status.pages(), Cd.Const(b, 0), Cd.Ref.local{1n+t}, Cd.Reg.put(q, Cd.Ref.reg{2}, t1))
  +s1 = Cd.Give(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask)
  +s2 = Cd.Test(Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), s1)
  +s3 = Cd.Test(Ma.Op.lt{}, l, t2, n, s2)
  +s4 = Cd.Give(Ma.Op.add{}, Cd.Ref.reg{p}, x, t, s3)
  +eno : {Out.labs(no) == Out.labs(r) : Nat} = give.labs(Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, d, r)
  +eyes : {Out.labs(yes) == Out.labs(r) : Nat} =
    %eno : {Out.labs(yes) == _ : Nat}
    %go.labs(Cd.Out.count(r), no) : {Out.labs(yes) == _ : Nat}
    %reg.put.labs(p, l, t3) : {Out.labs(yes) == _ : Nat}
    give.labs(Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, Cd.Reg.put(p, l, t3))
  +eask : {Out.labs(ask) == Out.labs(r) : Nat} =
    %eyes : {Out.labs(ask) == _ : Nat}
    %test.labs(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n, yes) : {Out.labs(ask) == _ : Nat}
    %reg.put.labs(q, Cd.Ref.reg{2}, t1) : {Out.labs(ask) == _ : Nat}
    host.put.labs(Cd.Status.pages(), Cd.Const(b, 0), Cd.Ref.local{1n+t}, Cd.Reg.put(q, Cd.Ref.reg{2}, t1))
  +es3 : {Out.labs(s3) == Out.labs(r) : Nat} =
    %eask : {Out.labs(s3) == _ : Nat}
    %give.labs(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask) : {Out.labs(s3) == _ : Nat}
    %test.labs(Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), s1) : {Out.labs(s3) == _ : Nat}
    test.labs(Ma.Op.lt{}, l, t2, n, s2)
  +es4 : {Out.labs(s4) == Nat.add(Ref.labs(x), Out.labs(r)) : Nat} =
    %es3 : {Out.labs(s4) == Nat.add(Ref.labs(x), _) : Nat}
    give.labs(Ma.Op.add{}, Cd.Ref.reg{p}, x, t, s3)
  %L.eq([Ref.labs(x), Out.labs(r)], [], L.P{L.P{L.V{0n}, L.C{0n}}, L.P{L.V{0n}, L.V{1n}}}, L.p.P6(), {==}) : {Out.labs(Cd.Test(Ma.Op.lt{}, x, t2, n, s4)) == _ : Nat}
  %es4 : {Out.labs(Cd.Test(Ma.Op.lt{}, x, t2, n, s4)) == Nat.add(Nat.add(Ref.labs(x), 0n), _) : Nat}
  test.labs(Ma.Op.lt{}, x, t2, n, s4)

# Arithmetic & Bool.pick helpers
# ------------------------------

def pick.steps.le(b: Bool, +a: List<&2, Cd.Step>, +c: List<&2, Cd.Step>, +bound: Nat,
  ha: K.Yes(Nat.is_le(Steps.labs(a), bound)),
  hc: K.Yes(Nat.is_le(Steps.labs(c), bound))) ->
  K.Yes(Nat.is_le(Steps.labs(Bool.pick(List<&2, Cd.Step>, b, a, c)), bound)):
  match b:
    case True{}:
      ha
    case False{}:
      hc

def pick.out.le(b: Bool, +a: Cd.Out, +c: Cd.Out, +bound: Nat,
  ha: K.Yes(Nat.is_le(Out.labs(a), bound)),
  hc: K.Yes(Nat.is_le(Out.labs(c), bound))) ->
  K.Yes(Nat.is_le(Out.labs(Bool.pick(Cd.Out, b, a, c)), bound)):
  match b:
    case True{}:
      ha
    case False{}:
      hc

def x0.labs(x: Cd.Ref, y: Cd.Ref) -> K.Yes(Nat.is_le(Nat.add(Ref.labs(x), 0n), Nat.add(add.labs6(x), ( Ref.labs(y))))):
  L.le([Ref.labs(x), Ref.labs(y)], Nil{}, L.P{L.V{0n}, L.C{0n}}, L.p.P6(), {==})

def xy.labs(x: Cd.Ref, y: Cd.Ref) -> K.Yes(Nat.is_le(Nat.add(Ref.labs(x), ( Ref.labs(y))), Nat.add(add.labs6(x), ( Ref.labs(y))))):
  L.le([Ref.labs(x), Ref.labs(y)], Nil{}, L.P{L.V{0n}, L.V{1n}}, L.p.P6(), {==})

def x0.labs2(x: Cd.Ref, y: Cd.Ref) -> K.Yes(Nat.is_le(Nat.add(Nat.add(Ref.labs(x), 0n), 0n), Nat.add(add.labs6(x), ( Ref.labs(y))))):
  L.le([Ref.labs(x), Ref.labs(y)], Nil{}, L.P{L.P{L.V{0n}, L.C{0n}}, L.C{0n}}, L.p.P6(), {==})


def le.step.xy(+a: Nat, +b: Nat) -> K.Yes(Nat.is_le(Nat.add(Nat.add(a, b), 0n), Nat.add(Nat.add(a, a), b))):
  L.le([a, b], Nil{}, L.P{L.P{L.V{0n}, L.V{1n}}, L.C{0n}}, L.p.P6(), {==})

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

def add.labs3(x: Nt.Exp, r: Cd.Out) -> Nat:
  Nat.add(Exp.ref.labs(x), Out.labs(r))


def add.labs2(+x: Nt.Exp) -> Nat:
  Nat.add(Exp.ref.labs(x), Exp.ref.labs(x))

def add.labs5(x: Nt.Exp, y: Nt.Exp) -> Nat:
  Nat.add(add.labs2(x), Exp.ref.labs(y))


def add.labs(x: Nt.Exp, y: Nt.Exp, r: Cd.Out) -> Nat:
  Nat.add(Nat.add(Exp.ref.labs(x), Exp.ref.labs(y)), Out.labs(r))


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
      Nat.add(Exp.labs(x), Nat.add(Exp.labs(y), add.labs5(x, y)))
    case Nt.Exp.if{o, +x, +y, a, b}:
      Nat.add(Test.labs(o),
        Nat.add(add.labs5(x, y),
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
        Nat.add(add.labs5(x, y),
          Nat.add(Exp.labs(x), Nat.add(Exp.labs(y), Nat.add(Ins.labs(a), Ins.labs(b))))))
    case Nt.Ins.cell{t, es, d}:
      Nat.add(Cell.labs(t), Nat.add(Exps.labs(es), Ins.labs(d)))
    case Nt.Ins.call{_, es, d}:
      Nat.add(Exps.labs(es), Ins.labs(d))
    case Nt.Ins.fix{o, +x, +y, a, _, es, d}:
      Nat.add(Test.labs(o),
        Nat.add(add.labs5(x, y),
          Nat.add(Exp.labs(x), Nat.add(Exp.labs(y), Nat.add(Exp.labs(a), Nat.add(Exps.labs(es), Ins.labs(d)))))))
    case Nt.Ins.store{a, _, e, d}:
      Nat.add(Exp.arg.labs(a), Nat.add(Exp.arg.labs(e), Ins.labs(d)))
    case Nt.Ins.set{_, e, d}:
      Nat.add(Exp.arg.labs(e), Ins.labs(d))
    case Nt.Ins.put{a, x, e, d}:
      Nat.add(Exp.arg.labs(a), Nat.add(Exp.arg.labs(x), Nat.add(Exp.arg.labs(e), Ins.labs(d))))
    case Nt.Ins.grow{+e, d}:
      Nat.add(Exp.labs(e), Nat.add(add.labs2(e), Ins.labs(d)))
    case Nt.Ins.flat_get{e, d}:
      Nat.add(Exp.arg.labs(e), Ins.labs(d))
    case Nt.Ins.flat_set{a, e, d}:
      Nat.add(Exp.arg.labs(a), Nat.add(Exp.arg.labs(e), Ins.labs(d)))
    case Nt.Ins.flat_grow{+e, d}:
      Nat.add(Exp.labs(e), Nat.add(add.labs2(e), Ins.labs(d)))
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

def exp.ref.labs(e: Nt.Exp, +ok: Bool, +t: Nat) -> {Ref.labs(Cd.Exp.ref(e, ok, t)) == Exp.ref.labs(e) : Nat}:
  match e:
    case Nt.Exp.loc{_}:
      {==}
    case Nt.Exp.imm{+w}:
      wd.ref.labs(w)
    case Nt.Exp.reg{_}:
      {==}
    case Nt.Exp.load{+x, +i}:
      {\{True: \{Nt.Exp.loc: _ => {==}; \{Nt.Exp.imm: _ => {==}; \{Nt.Exp.reg: _ => {==}; \{Nt.Exp.load: _ => _ => {==}; \{Nt.Exp.field: _ => _ => _ => {==}; \{Nt.Exp.byte: _ => _ => {==}; \{Nt.Exp.op: _ => _ => _ => {==}; \{Nt.Exp.if: _ => _ => _ => _ => _ => {==}; \{}}}}}}}}}; \{False: _ => {==}; \{}}} : @ok2: Bool -> @e2: Nt.Exp -> {Ref.labs(Maybe.default(&2, Cd.Ref, Cd.Load.ref(ok2, e2, i), Cd.Ref.local{t})) == 0n : Nat}}(ok && Nat.is_lt(i, 1000n), x)
    case Nt.Exp.field{_, _, _}:
      {==}
    case Nt.Exp.byte{_, _}:
      {==}
    case Nt.Exp.op{_, _, _}:
      {==}
    case Nt.Exp.if{_, _, _, _, _}:
      {==}

def le.step.self(+a: Nat) -> K.Yes(Nat.is_le(Nat.add(Nat.add(a, 0n), 0n), a)):
  L.le([a], Nil{}, L.P{L.P{L.V{0n}, L.C{0n}}, L.C{0n}}, L.V{0n}, {==})

def le.step.one(+a: Nat) -> K.Yes(Nat.is_le(Nat.add(Nat.add(a, 1n), 0n), Nat.add(1n, a))):
  L.le([a], Nil{}, L.P{L.P{L.V{0n}, L.C{1n}}, L.C{0n}}, L.P{L.C{1n}, L.V{0n}}, {==})

def special.is.labs(s: Nt.Special, +x: Cd.Ref) ->
  K.Yes(Nat.is_le(Steps.labs(Cd.Special.is(s, x)), Ref.labs(x))):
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
  K.Yes(Nat.is_le(Steps.labs(Cd.Count.is(n, x)), Ref.labs(x))):
  match n:
    case 0n:
      le.step.self(Ref.labs(x))
    case 1n++p:
      pick.steps.le(Nat.is_lt(p, 15n),
        [Te.need.Const(x, p)],
        Cd.Never(x), Ref.labs(x), le.step.self(Ref.labs(x)), le.step.self(Ref.labs(x)))

def fields.is.some(+s0: Nt.Special, +n: Nat, +x: Cd.Ref) ->
  K.Yes(Nat.is_le(Steps.labs(Con{Bool.pick(Cd.Step, Te2.is_eq.of2(s0, n),
    Te2.hit.kind(x), Te2.need.no(x)), Cd.Count.is(n, x)}),
    add.labs6(x))):
  +st = Bool.pick(Cd.Step, Te2.is_eq.of2(s0, n),
    Te2.hit.kind(x), Te2.need.no(x))
  +hx : K.Yes(Nat.is_le(Nat.add(Ref.labs(x), 0n), Ref.labs(x))) =
    L.le([Ref.labs(x)], Nil{}, L.P{L.V{0n}, L.C{0n}}, L.V{0n}, {==})
  +hs = By.bool(Te2.is_eq.of2(s0, n), b => K.Yes(Nat.is_le(Step.labs(Bool.pick(Cd.Step, b, Te2.hit.kind(x), Te2.need.no(x))), Ref.labs(x))), hx, hx)
  L.le([Step.labs(st), Steps.labs(Cd.Count.is(n, x)), Ref.labs(x)], [L.F{L.V{0n}, L.V{2n}}, L.F{L.V{1n}, L.V{2n}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.V{2n}}, (hs, (count.is.labs(n, x), {==})))

def test.steps.labs(o: Nt.Test, +x: Cd.Ref, +y: Cd.Ref) ->
  K.Yes(Nat.is_le(Steps.labs(Cd.Test.steps(o, x, y)), Nat.add(Test.labs(o), Nat.add(add.labs6(x), Ref.labs(y))))):
  match o:
    case Nt.Test.eq{}:
      le.step.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Test.lt{}:
      le.step.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Test.is_ctor{}:
      x0.labs2(x, y)
    case Nt.Test.ctor{+k}:
      +s1 = Te.is.of(k, x)
      +s2 : List<&2, Cd.Step> = [Te.need.kind(x, k)]
      %Equal.sym(Nat, Steps.labs(Cd.Steps.join(s1, s2)), Nat.add(Steps.labs(s1), Steps.labs(s2)), steps.join.labs(s1, s2)) :
        K.Yes(Nat.is_le(_, Nat.add(1n, Nat.add(add.labs6(x), Ref.labs(y)))))
      L.le([Steps.labs(s1), Ref.labs(x), Ref.labs(y)], [L.F{L.V{0n}, L.V{1n}}], L.P{L.V{0n}, L.P{L.P{L.V{1n}, L.C{1n}}, L.C{0n}}}, L.P{L.C{1n}, L.P{L.P{L.V{1n}, L.V{1n}}, L.V{2n}}}, (special.is.labs(Nt.Special.of(k), x), {==}))
    case Nt.Test.count{+k, +n}:
      L.le([Steps.labs(Cd.Fields.is(Nt.Special.of(k), n, x)), Ref.labs(x), Ref.labs(y)], [L.F{L.V{0n}, L.P{L.V{1n}, L.V{1n}}}], L.V{0n}, L.P{L.P{L.V{1n}, L.V{1n}}, L.V{2n}}, ({\{Nt.Special.none: L.le([Steps.labs(Cd.Count.is(n, x)), Ref.labs(x)], [L.F{L.V{0n}, L.V{1n}}], L.V{0n}, L.P{L.V{1n}, L.V{1n}}, (count.is.labs(n, x), {==})); \{Nt.Special.zero: fields.is.some(Nt.Special.zero{}, n, x); \{Nt.Special.succ: fields.is.some(Nt.Special.succ{}, n, x); \{Nt.Special.wnil: fields.is.some(Nt.Special.wnil{}, n, x); \{Nt.Special.wcon: fields.is.some(Nt.Special.wcon{}, n, x); \{Nt.Special.u32: fields.is.some(Nt.Special.u32{}, n, x); \{}}}}}}} : @s3: Nt.Special -> K.Yes(Nat.is_le(Steps.labs(Cd.Fields.is(s3, n, x)), add.labs6(x)))}(Nt.Special.of(k)), {==}))
    case Nt.Test.exact{+k, +n}:
      +s = Nt.Special.of(k)
      +p = Bool.pick(List<&2, Cd.Step>, Te2.is_eq.of2(s, n), Cd.Special.is(s, x), Nil{})
      +c = Cd.Cell.is(n, k, x)
      +hp = pick.steps.le(Te2.is_eq.of2(s, n), Cd.Special.is(s, x), Nil{}, Ref.labs(x), special.is.labs(s, x), K.le.of_zero(Ref.labs(x)))
      %Equal.sym(Nat, Steps.labs(Cd.Steps.join(p, c)), Nat.add(Steps.labs(p), Steps.labs(c)), steps.join.labs(p, c)) :
        K.Yes(Nat.is_le(_, Nat.add(1n, Nat.add(add.labs6(x), Ref.labs(y)))))
      L.le([Steps.labs(p), Steps.labs(c), Ref.labs(x), Ref.labs(y)], [L.F{L.V{0n}, L.V{2n}}, L.F{L.V{1n}, L.P{L.C{1n}, L.V{2n}}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.C{1n}, L.P{L.P{L.V{2n}, L.V{2n}}, L.V{3n}}}, (hp, (By.nat(n, n2 => K.Yes(Nat.is_le(Steps.labs(Cd.Cell.is(n2, k, x)), Nat.add(1n, Ref.labs(x)))), le.step.one(Ref.labs(x)), +p2 => pick.steps.le(Nat.is_lt(p2, 15n), [Te.need.high(x, k, p2)], Cd.Never(x), Nat.add(1n, Ref.labs(x)), le.step.one(Ref.labs(x)), L.le([Ref.labs(x)], Nil{}, L.P{L.P{L.V{0n}, L.C{0n}}, L.C{0n}}, L.P{L.C{1n}, L.V{0n}}, {==}))), {==})))
    case Nt.Test.is_pair{}:
      x0.labs2(x, y)
    case Nt.Test.pair{_}:
      x0.labs2(x, y)
    case Nt.Test.live{}:
      x0.labs2(x, y)
    case Nt.Test.fun{}:
      x0.labs2(x, y)
    case Nt.Test.exp{}:
      x0.labs2(x, y)
    case Nt.Test.is_lab{}:
      x0.labs2(x, y)
    case Nt.Test.lab{_}:
      L.le([Ref.labs(x), Ref.labs(y)], Nil{}, L.P{L.P{L.V{0n}, L.C{1n}}, L.C{0n}}, L.P{L.C{1n}, L.p.P6()}, {==})
    case Nt.Test.same{}:
      le.step.xy(Ref.labs(x), Ref.labs(y))
    case Nt.Test.rfl{}:
      x0.labs2(x, y)
    case Nt.Test.nil{}:
      x0.labs2(x, y)
    case Nt.Test.con{}:
      x0.labs2(x, y)
    case Nt.Test.none{}:
      x0.labs2(x, y)
    case Nt.Test.small{}:
      x0.labs2(x, y)
    case Nt.Test.bits{}:
      L.le([Ref.labs(x), Ref.labs(y)], Nil{}, L.P{L.P{L.V{0n}, L.C{0n}}, L.P{L.P{L.V{1n}, L.C{0n}}, L.C{0n}}}, L.p.P6(), {==})
    case Nt.Test.num{_}:
      x0.labs2(x, y)
    case Nt.Test.rel{+r}:
      match r:
        case Nt.Rel.eq{}:
          le.step.xy(Ref.labs(x), Ref.labs(y))
        case Nt.Rel.lt{}:
          le.step.xy(Ref.labs(x), Ref.labs(y))
        case Nt.Rel.bit{}:
          x0.labs2(x, y)
    case Nt.Test.ptr{}:
      x0.labs2(x, y)
    case Nt.Test.data{}:
      x0.labs2(x, y)
    case Nt.Test.fwd{}:
      x0.labs2(x, y)
    case Nt.Test.arr{}:
      x0.labs2(x, y)
    case Nt.Test.unique{}:
      x0.labs2(x, y)

def prim.calc.labs(p: Nt.Prim, +x: Cd.Ref, +y: Cd.Ref) ->
  K.Yes(Nat.is_le(Calc.labs(Cd.Prim.calc(p, x, y)), Nat.add(add.labs6(x), Ref.labs(y)))):
  match p:
    case Nt.Prim.nat_add{}:
      xy.labs(x, y)
    case Nt.Prim.nat_sub{}:
      xy.labs(x, y)
    case Nt.Prim.nat_mul{}:
      xy.labs(x, y)
    case Nt.Prim.nat_double{}:
      L.le([Ref.labs(x), Ref.labs(y)], Nil{}, L.P{L.V{0n}, L.V{0n}}, L.p.P6(), {==})
    case Nt.Prim.nat_pred{}:
      x0.labs(x, y)
    case Nt.Prim.nat_div{}:
      xy.labs(x, y)
    case Nt.Prim.nat_mod{}:
      xy.labs(x, y)
    case Nt.Prim.u32_add{}:
      xy.labs(x, y)
    case Nt.Prim.u32_sub{}:
      xy.labs(x, y)
    case Nt.Prim.u32_mul{}:
      xy.labs(x, y)
    case Nt.Prim.u32_div{}:
      xy.labs(x, y)
    case Nt.Prim.u32_mod{}:
      xy.labs(x, y)
    case Nt.Prim.u32_and{}:
      xy.labs(x, y)
    case Nt.Prim.u32_or{}:
      xy.labs(x, y)
    case Nt.Prim.u32_xor{}:
      xy.labs(x, y)
    case Nt.Prim.u32_not{}:
      x0.labs(x, y)
    case Nt.Prim.u32_inc{}:
      x0.labs(x, y)
    case Nt.Prim.u32_shl{}:
      x0.labs(x, y)
    case Nt.Prim.u32_shr{}:
      x0.labs(x, y)
    case Nt.Prim.u32_shln{}:
      xy.labs(x, y)
    case Nt.Prim.u32_shrn{}:
      xy.labs(x, y)
    case Nt.Prim.u32_to_nat{}:
      x0.labs(x, y)
    case Nt.Prim.u32_count{_}:
      x0.labs(x, y)
    case Nt.Prim.u32_from_nat{}:
      x0.labs(x, y)
    case Nt.Prim.u32_fit{_}:
      L.le([Ref.labs(x), Ref.labs(y)], Nil{}, L.P{L.V{0n}, L.P{L.C{0n}, L.C{0n}}}, L.p.P6(), {==})
    case Nt.Prim.word_u32{_}:
      x0.labs(x, y)
    case Nt.Prim.word_nat{_}:
      x0.labs(x, y)
    case Nt.Prim.u32_word{}:
      x0.labs(x, y)
    case Nt.Prim.word_tail{_}:
      x0.labs(x, y)
    case Nt.Prim.f32{_}:
      xy.labs(x, y)

def load.put.labs(+x: Cd.Ref, +i: Nat, +d: Nat, +r: Cd.Out) ->
  {Out.labs(Cd.Load.put(x, i, d, r)) == Nat.add(Ref.labs(x), Out.labs(r)) : Nat}:
  %K.add.zero(Ref.labs(x)) : {Out.labs(Cd.Load.put(x, i, d, r)) == Nat.add(_, Out.labs(r)) : Nat}
  give.labs(Ma.Op.load{}, x, Cd.Num(i), d, r)

def field.put.some(+s0: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out) ->
  K.Yes(Nat.is_le(Out.labs(Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(Cd.Load.put(x, i, d, r)),
    Cd.Calc.put(Cd.Special.field(s0, i, x), d, Cd.Go(Cd.Out.count(r), Cd.Load.put(x, i, d, r))))),
    Nat.add(Nat.mul(3n, Ref.labs(x)), Out.labs(r)))):
  +t4 = Cd.Special.field(s0, i, x)
  -t2 = Nat.add(Ref.labs(x), Out.labs(r))
  -t3 = Nat.add(Nat.add(Ref.labs(x), 0n), Nat.add(Ref.labs(x), t2))
  +t1 = K.add.zero(Ref.labs(x))
  +cell = Cd.Load.put(x, i, d, r)
  +g = Cd.Go(Cd.Out.count(r), cell)
  +c = Cd.Calc.put(t4, d, g)
  -t5 = Te2.Test.kind(x, cell, c)
  +ecell = load.put.labs(x, i, d, r)
  +eg : {Out.labs(g) == t2 : Nat} =
    %ecell : {Out.labs(g) == _ : Nat}
    go.labs(Cd.Out.count(r), cell)
  +ec : {Out.labs(c) == Nat.add(Ref.labs(x), t2) : Nat} =
    %{\{Nt.Special.succ: _ => t1; \{Nt.Special.wcon: \{Zero: t1; \{Succ: _ => t1; \{}}}; \{Nt.Special.zero: _ => t1; \{Nt.Special.wnil: _ => t1; \{Nt.Special.u32: _ => t1; \{Nt.Special.none: _ => t1; \{}}}}}}} : @s2: Nt.Special -> @i2: Nat -> {Calc.labs(Cd.Special.field(s2, i2, x)) == Ref.labs(x) : Nat}}(s0, i) : {Out.labs(c) == Nat.add(_, t2) : Nat}
    %eg : {Out.labs(c) == Nat.add(Calc.labs(t4), _) : Nat}
    calc.put.labs(t4, d, g)
  +et : {Out.labs(t5) ==
         t3 : Nat} =
    %ec : {Out.labs(t5) == Nat.add(Nat.add(Ref.labs(x), 0n), _) : Nat}
    test.labs(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(cell), c)
  %Equal.sym(Nat, Out.labs(t5),
    t3, et) :
    K.Yes(Nat.is_le(_, Nat.add(Nat.mul(3n, Ref.labs(x)), Out.labs(r))))
  L.le([Ref.labs(x), Out.labs(r)], Nil{}, L.P{L.P{L.V{0n}, L.C{0n}}, L.P{L.V{0n}, L.P{L.V{0n}, L.V{1n}}}}, L.p.M3(), {==})

def field.put.labs(s: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out) ->
  K.Yes(Nat.is_le(Out.labs(Cd.Field.put(s, i, x, d, r)), Nat.add(Nat.mul(3n, Ref.labs(x)), Out.labs(r)))):
  match s:
    case Nt.Special.none{}:
      %Equal.sym(Nat, Out.labs(Cd.Load.put(x, i, d, r)), Nat.add(Ref.labs(x), Out.labs(r)), load.put.labs(x, i, d, r)) :
        K.Yes(Nat.is_le(_, Nat.add(Nat.mul(3n, Ref.labs(x)), Out.labs(r))))
      L.le([Ref.labs(x), Out.labs(r)], Nil{}, L.P{L.V{0n}, L.V{1n}}, L.p.M3(), {==})
    case Nt.Special.zero{}:
      field.put.some(s, i, x, d, r)
    case Nt.Special.succ{}:
      field.put.some(s, i, x, d, r)
    case Nt.Special.wnil{}:
      field.put.some(s, i, x, d, r)
    case Nt.Special.wcon{}:
      field.put.some(s, i, x, d, r)
    case Nt.Special.u32{}:
      field.put.some(s, i, x, d, r)

# Expressions, argument lists, cells, and instructions
# ----------------------------------------------------

def exp.put.labs(e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out) ->
  K.Yes(Nat.is_le(Out.labs(Cd.Exp.put(e, d, t, r)), Nat.add(Exp.labs(e), Out.labs(r)))):
  match e:
    case Nt.Exp.loc{+i}:
      %Equal.sym(Nat, Out.labs(Cd.Give(Ma.Op.move{}, Cd.Ref.local{i}, Cd.Ref.any{}, d, r)), Out.labs(r),
        give.labs(Ma.Op.move{}, Cd.Ref.local{i}, Cd.Ref.any{}, d, r)) :
        K.Yes(Nat.is_le(_, Out.labs(r)))
      K.le.refl(Out.labs(r))
    case Nt.Exp.imm{+w}:
      %Equal.sym(Nat, Out.labs(Cd.Give(Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, d, r)),
        Nat.add(Nat.add(Ref.labs(Cd.Wd.ref(w)), 0n), Out.labs(r)),
        give.labs(Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, d, r)) :
        K.Yes(Nat.is_le(_, Nat.add(Wd.labs(w), Out.labs(r))))
      %Equal.sym(Nat, Ref.labs(Cd.Wd.ref(w)), Wd.labs(w), wd.ref.labs(w)) :
        K.Yes(Nat.is_le(Nat.add(Nat.add(_, 0n), Out.labs(r)), Nat.add(Wd.labs(w), Out.labs(r))))
      L.le([Wd.labs(w), Out.labs(r)], Nil{}, L.p.P14(), L.P{L.V{0n}, L.V{1n}}, {==})
    case Nt.Exp.reg{+i}:
      %Equal.sym(Nat, Out.labs(Cd.Give(Ma.Op.move{}, Te.reg.of2(i), Cd.Ref.any{}, d, r)), Out.labs(r),
        give.labs(Ma.Op.move{}, Te.reg.of2(i), Cd.Ref.any{}, d, r)) :
        K.Yes(Nat.is_le(_, Out.labs(r)))
      K.le.refl(Out.labs(r))
    case Nt.Exp.load{+x, +i}:
      +t2 = Cd.Exp.ref(x, False{}, t)
      +o0 = Te.Give.move(e, t, d, r)
      +o1 = Te.put.ref(x, t, i, d, r)
      +o2 = Cd.Load.put(Cd.Ref.local{t}, i, d, r)
      +t1 = Cd.Exp.put(x, t, t, o2)
      +h0 : K.Yes(Nat.is_le(Out.labs(o0), Nat.add(Exp.labs(x), Out.labs(r)))) =
        %Equal.sym(Nat, Out.labs(o0), Nat.add(Nat.add(Ref.labs(Cd.Exp.ref(e, True{}, t)), 0n), Out.labs(r)),
          give.labs(Ma.Op.move{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, d, r)) :
          K.Yes(Nat.is_le(_, Nat.add(Exp.labs(x), Out.labs(r))))
        %Equal.sym(Nat, Ref.labs(Cd.Exp.ref(e, True{}, t)), 0n, exp.ref.labs(e, True{}, t)) :
          K.Yes(Nat.is_le(Nat.add(Nat.add(_, 0n), Out.labs(r)), Nat.add(Exp.labs(x), Out.labs(r))))
        L.le([Exp.labs(x), Out.labs(r)], Nil{}, L.V{1n}, L.P{L.V{0n}, L.V{1n}}, {==})
      +h1 : K.Yes(Nat.is_le(Out.labs(o1), Nat.add(Exp.labs(x), Out.labs(r)))) =
        %Equal.sym(Nat, Out.labs(o1), Nat.add(Ref.labs(t2), Out.labs(r)),
          load.put.labs(t2, i, d, r)) :
          K.Yes(Nat.is_le(_, Nat.add(Exp.labs(x), Out.labs(r))))
        %Equal.sym(Nat, Ref.labs(t2), Exp.ref.labs(x), exp.ref.labs(x, False{}, t)) :
          K.Yes(Nat.is_le(Nat.add(_, Out.labs(r)), Nat.add(Exp.labs(x), Out.labs(r))))
        L.le([Exp.ref.labs(x), Exp.labs(x), Out.labs(r)], [L.F{L.V{0n}, L.V{1n}}], L.P{L.V{0n}, L.V{2n}}, L.P{L.V{1n}, L.V{2n}}, ({\{Nt.Exp.loc: _ => {==}; \{Nt.Exp.imm: w2 => K.le.refl(Wd.labs(w2)); \{Nt.Exp.reg: _ => {==}; \{Nt.Exp.load: x2 => _ => K.le.of_zero(Exp.labs(x2)); \{Nt.Exp.field: _ => +x2 => _ => K.le.of_zero(Nat.add(Exp.labs(x2), Nat.mul(3n, Exp.ref.labs(x2)))); \{Nt.Exp.byte: +x2 => +y2 => K.le.of_zero(Nat.add(Exp.labs(x2), Nat.add(Exp.labs(y2), Nat.add(Exp.ref.labs(x2), Exp.ref.labs(y2))))); \{Nt.Exp.op: _ => +x2 => +y2 => K.le.of_zero(Nat.add(Exp.labs(x2), Nat.add(Exp.labs(y2), add.labs5(x2, y2)))); \{Nt.Exp.if: o3 => +x2 => +y2 => a2 => b2 => K.le.of_zero(Nat.add(Test.labs(o3), Nat.add(add.labs5(x2, y2), Nat.add(Exp.labs(x2), Nat.add(Exp.labs(y2), Nat.add(Exp.labs(a2), Exp.labs(b2))))))); \{}}}}}}}}} : @e2: Nt.Exp -> K.Yes(Nat.is_le(Exp.ref.labs(e2), Exp.labs(e2)))}(x), {==}))
      +eo2 : {Out.labs(o2) == Out.labs(r) : Nat} = load.put.labs(Cd.Ref.local{t}, i, d, r)
      +h2 : K.Yes(Nat.is_le(Out.labs(t1), Nat.add(Exp.labs(x), Out.labs(r)))) =
        %eo2 :
          K.Yes(Nat.is_le(Out.labs(t1), Nat.add(Exp.labs(x), _)))
        exp.put.labs(x, t, t, o2)
      pick.out.le(Te2.is_some.of3(e), o0,
        Bool.pick(Cd.Out, Te2.is_some.of4(x), o1, t1),
        Nat.add(Exp.labs(x), Out.labs(r)), h0,
        pick.out.le(Te2.is_some.of4(x), o1, t1,
          Nat.add(Exp.labs(x), Out.labs(r)), h1, h2))
    case Nt.Exp.field{+k, +x, +i}:
      +o = Te.put.of(k, i, x, t, d, r)
      +t3 = Cd.Exp.put(x, t, t, o)
      +ho : K.Yes(Nat.is_le(Out.labs(o), Nat.add(Nat.mul(3n, Exp.ref.labs(x)), Out.labs(r)))) =
        %exp.ref.labs(x, False{}, t) :
          K.Yes(Nat.is_le(Out.labs(o), Nat.add(Nat.mul(3n, _), Out.labs(r))))
        field.put.labs(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r)
      +ht : K.Yes(Nat.is_le(Out.labs(o), Nat.add(Nat.add(Exp.labs(x), Nat.mul(3n, Exp.ref.labs(x))), Out.labs(r)))) =
        L.le([Out.labs(o), Exp.labs(x), Exp.ref.labs(x), Out.labs(r)], [L.F{L.V{0n}, L.P{L.M{3n, L.V{2n}}, L.V{3n}}}], L.V{0n}, L.P{L.P{L.V{1n}, L.M{3n, L.V{2n}}}, L.V{3n}}, (ho, {==}))
      +hf : K.Yes(Nat.is_le(Out.labs(t3), Nat.add(Nat.add(Exp.labs(x), Nat.mul(3n, Exp.ref.labs(x))), Out.labs(r)))) =
        L.le([Out.labs(t3), Out.labs(o), Exp.labs(x), Exp.ref.labs(x), Out.labs(r)], [L.f.V4(),
           L.F{L.V{1n}, L.P{L.M{3n, L.V{3n}}, L.V{4n}}}], L.V{0n}, L.P{L.P{L.V{2n}, L.M{3n, L.V{3n}}}, L.V{4n}}, (exp.put.labs(x, t, t, o), (ho, {==})))
      pick.out.le(Te2.is_some.of4(x), o, t3,
        Nat.add(Nat.add(Exp.labs(x), Nat.mul(3n, Exp.ref.labs(x))), Out.labs(r)), ht, hf)
    case Nt.Exp.byte{+x, +y}:
      +t5 = Cd.Exp.ref(x, True{}, t)
      +t4: L.E = L.P{L.P{L.V{3n}, L.V{4n}}, L.V{5n}}
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +o = Cd.Give(Ma.Op.byte{}, t5, Cd.Exp.ref(y, ok, u), d, r)
      +p = Te2.pick.put(y, ok, o, u)
      +eo : {Out.labs(o) == add.labs(x, y, r) : Nat} =
        %exp.ref.labs(x, True{}, t) :
          {Out.labs(o) == Nat.add(Nat.add(_, Exp.ref.labs(y)), Out.labs(r)) : Nat}
        %exp.ref.labs(y, ok, u) :
          {Out.labs(o) == Nat.add(Nat.add(Ref.labs(t5), _), Out.labs(r)) : Nat}
        give.labs(Ma.Op.byte{}, t5, Cd.Exp.ref(y, ok, u), d, r)
      +ho : K.Yes(Nat.is_le(Out.labs(o), add.labs(x, y, r))) =
        %Equal.sym(Nat, Out.labs(o), add.labs(x, y, r), eo) :
          K.Yes(Nat.is_le(_, add.labs(x, y, r)))
        K.le.refl(add.labs(x, y, r))
      +hp : K.Yes(Nat.is_le(Out.labs(p), Nat.add(Exp.labs(y), add.labs(x, y, r)))) =
        pick.out.le(Te2.is_some.of2(y, ok), o, Cd.Exp.put(y, u, u, o),
          Nat.add(Exp.labs(y), add.labs(x, y, r)),
          L.le([Out.labs(o), Exp.labs(y), Exp.ref.labs(x), Exp.ref.labs(y), Out.labs(r)], [L.F{L.V{0n}, L.P{L.P{L.V{2n}, L.V{3n}}, L.V{4n}}}], L.V{0n}, L.P{L.V{1n}, L.P{L.P{L.V{2n}, L.V{3n}}, L.V{4n}}}, (ho, {==})),
          L.le([Out.labs(Cd.Exp.put(y, u, u, o)), Out.labs(o), Exp.labs(y), Exp.ref.labs(x), Exp.ref.labs(y), Out.labs(r)], [L.f.V4(),
             L.F{L.V{1n}, t4}], L.V{0n}, L.P{L.V{2n}, t4}, (exp.put.labs(y, u, u, o), (ho, {==}))))
      +bnd = Nat.add(Nat.add(Exp.labs(x), Nat.add(Exp.labs(y), Nat.add(Exp.ref.labs(x), Exp.ref.labs(y)))), Out.labs(r))
      pick.out.le(Te2.is_some.of3(x), p, Cd.Exp.put(x, t, t, p), bnd,
        L.le([Out.labs(p), Exp.labs(x), Exp.labs(y), Exp.ref.labs(x), Exp.ref.labs(y), Out.labs(r)], [L.F{L.V{0n}, L.P{L.V{2n}, t4}}], L.V{0n}, L.P{L.P{L.V{1n}, L.p.V6()}, L.V{5n}}, (hp, {==})),
        L.le([Out.labs(Cd.Exp.put(x, t, t, p)), Out.labs(p), Exp.labs(x), Exp.labs(y), Exp.ref.labs(x), Exp.ref.labs(y), Out.labs(r)], [L.f.V4(),
           L.F{L.V{1n}, L.P{L.V{3n}, L.P{L.P{L.V{4n}, L.V{5n}}, L.V{6n}}}}], L.V{0n}, L.P{L.P{L.V{2n}, L.p.V2()}, L.V{6n}}, (exp.put.labs(x, t, t, p), (hp, {==}))))
    case Nt.Exp.op{+op, +x, +y}:
      +t8: L.E = L.P{L.P{L.V{3n}, L.V{3n}}, L.V{4n}}
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +rx = Cd.Exp.ref(x, True{}, t)
      +ry = Cd.Exp.ref(y, ok, u)
      +t7 = xy.labs(rx, ry)
      +t6 = x0.labs(rx, ry)
      +c = Cd.Op.calc(op, rx, ry)
      +q = Cd.Calc.put(c, d, r)
      +p = Te2.pick.put(y, ok, q, u)
      +hc : K.Yes(Nat.is_le(Calc.labs(c), add.labs5(x, y))) =
        %exp.ref.labs(x, True{}, t) :
          K.Yes(Nat.is_le(Calc.labs(c), Nat.add(Nat.add(_, _), Exp.ref.labs(y))))
        %exp.ref.labs(y, ok, u) :
          K.Yes(Nat.is_le(Calc.labs(c), Nat.add(add.labs6(rx), _)))
        {\{Nt.Op.q1: t6; \{Nt.Op.succ: t6; \{Nt.Op.cons: t7; \{Nt.Op.snoc: t7; \{Nt.Op.to_u32: t6; \{Nt.Op.label: t6; \{Nt.Op.build: t7; \{Nt.Op.odd: t6; \{Nt.Op.data: t6; \{Nt.Op.prim: p2 => prim.calc.labs(p2, rx, ry); \{Nt.Op.move: t7; \{Nt.Op.adr: t6; \{Nt.Op.fwd: t6; \{Nt.Op.size: t7; \{Nt.Op.plus: t7; \{Nt.Op.minus: t7; \{Nt.Op.at: t7; \{Nt.Op.span: t7; \{Nt.Op.add: t7; \{Nt.Op.sub: t7; \{Nt.Op.half: t6; \{Nt.Op.words: t6; \{Nt.Op.slot: t7; \{Nt.Op.left: t6; \{Nt.Op.right: t6; \{Nt.Op.from: t6; \{Nt.Op.count: t6; \{Nt.Op.arr: t7; \{Nt.Op.num: t6; \{Nt.Op.mul: t7; \{Nt.Op.u32_of_num: t6; \{Nt.Op.share: t6; \{Nt.Op.keep: t7; \{Nt.Op.own: t7; \{Nt.Op.fresh: t6; \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : @o4: Nt.Op -> K.Yes(Nat.is_le(Calc.labs(Cd.Op.calc(o4, rx, ry)), Nat.add(add.labs6(rx), Ref.labs(ry))))}(op)
      +hq : K.Yes(Nat.is_le(Out.labs(q), Nat.add(add.labs5(x, y), Out.labs(r)))) =
        %Equal.sym(Nat, Out.labs(q), Nat.add(Calc.labs(c), Out.labs(r)), calc.put.labs(c, d, r)) :
          K.Yes(Nat.is_le(_, Nat.add(add.labs5(x, y), Out.labs(r))))
        L.le([Calc.labs(c), Exp.ref.labs(x), Exp.ref.labs(y), Out.labs(r)], [L.F{L.V{0n}, L.P{L.P{L.V{1n}, L.V{1n}}, L.V{2n}}}], L.P{L.V{0n}, L.V{3n}}, L.P{L.P{L.P{L.V{1n}, L.V{1n}}, L.V{2n}}, L.V{3n}}, (hc, {==}))
      +bp = Nat.add(Exp.labs(y), Nat.add(add.labs5(x, y), Out.labs(r)))
      +hp : K.Yes(Nat.is_le(Out.labs(p), bp)) =
        pick.out.le(Te2.is_some.of2(y, ok), q, Cd.Exp.put(y, u, u, q), bp,
          L.le([Out.labs(q), Exp.labs(y), Exp.ref.labs(x), Exp.ref.labs(y), Out.labs(r)], [L.F{L.V{0n}, L.P{L.P{L.P{L.V{2n}, L.V{2n}}, L.V{3n}}, L.V{4n}}}], L.V{0n}, L.P{L.V{1n}, L.P{L.P{L.P{L.V{2n}, L.V{2n}}, L.V{3n}}, L.V{4n}}}, (hq, {==})),
          L.le([Out.labs(Cd.Exp.put(y, u, u, q)), Out.labs(q), Exp.labs(y), Exp.ref.labs(x), Exp.ref.labs(y), Out.labs(r)], [L.f.V4(),
             L.F{L.V{1n}, L.P{t8, L.V{5n}}}], L.V{0n}, L.P{L.V{2n}, L.P{t8, L.V{5n}}}, (exp.put.labs(y, u, u, q), (hq, {==}))))
      +bnd = Nat.add(Nat.add(Exp.labs(x), Nat.add(Exp.labs(y), add.labs5(x, y))), Out.labs(r))
      pick.out.le(Te2.is_some.of3(x), p, Cd.Exp.put(x, t, t, p), bnd,
        L.le([Out.labs(p), Exp.labs(x), Exp.labs(y), Exp.ref.labs(x), Exp.ref.labs(y), Out.labs(r)], [L.F{L.V{0n}, L.P{L.V{2n}, L.P{t8, L.V{5n}}}}], L.V{0n}, L.P{L.P{L.V{1n}, L.P{L.V{2n}, t8}}, L.V{5n}}, (hp, {==})),
        L.le([Out.labs(Cd.Exp.put(x, t, t, p)), Out.labs(p), Exp.labs(x), Exp.labs(y), Exp.ref.labs(x), Exp.ref.labs(y), Out.labs(r)], [L.f.V4(),
           L.F{L.V{1n}, L.P{L.V{3n}, L.P{p.P(), L.V{6n}}}}], L.V{0n}, L.P{L.P{L.V{2n}, L.P{L.V{3n}, p.P()}}, L.V{6n}}, (exp.put.labs(x, t, t, p), (hp, {==}))))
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
      +p = Te2.pick.put(y, ok, q, u)
      +hm = exp.put.labs(b, d, t, r)
      +hh0 : K.Yes(Nat.is_le(Out.labs(h), Nat.add(Exp.labs(a), Out.labs(m)))) =
        %go.labs(Cd.Out.count(r), m) : K.Yes(Nat.is_le(Out.labs(h), Nat.add(Exp.labs(a), _)))
        exp.put.labs(a, d, t, gm)
      +hh : K.Yes(Nat.is_le(Out.labs(h), Nat.add(Exp.labs(a), Nat.add(Exp.labs(b), Out.labs(r))))) =
        L.le([Out.labs(h), Out.labs(m), Exp.labs(a), Exp.labs(b), Out.labs(r)], [L.f.V4(),
           L.F{L.V{1n}, L.P{L.V{3n}, L.V{4n}}}], L.V{0n}, L.p.V6(), (hh0, (hm, {==})))
      +hss : K.Yes(Nat.is_le(Steps.labs(ss), Nat.add(Test.labs(op), add.labs5(x, y)))) =
        %exp.ref.labs(x, True{}, t) :
          K.Yes(Nat.is_le(Steps.labs(ss), Nat.add(Test.labs(op), Nat.add(Nat.add(_, _), Exp.ref.labs(y)))))
        %exp.ref.labs(y, ok, u) :
          K.Yes(Nat.is_le(Steps.labs(ss), Nat.add(Test.labs(op), Nat.add(add.labs6(rx), _))))
        test.steps.labs(op, rx, ry)
      +bq = Nat.add(Test.labs(op), Nat.add(add.labs5(x, y),
        Nat.add(Exp.labs(a), Nat.add(Exp.labs(b), Out.labs(r)))))
      +hq : K.Yes(Nat.is_le(Out.labs(q), bq)) =
        %Equal.sym(Nat, Out.labs(q), Nat.add(Steps.labs(ss), Out.labs(h)), steps.put.labs(ss, Cd.Out.count(h), Cd.Out.count(m), h)) :
          K.Yes(Nat.is_le(_, bq))
        L.le([Steps.labs(ss), Out.labs(h), Test.labs(op), Exp.ref.labs(x), Exp.ref.labs(y), Exp.labs(a), Exp.labs(b), Out.labs(r)], [L.F{L.V{0n}, L.P{L.V{2n}, L.P{L.P{L.V{3n}, L.V{3n}}, L.V{4n}}}},
           L.F{L.V{1n}, L.P{L.V{5n}, L.P{L.V{6n}, L.V{7n}}}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.P{L.P{L.P{L.V{3n}, L.V{3n}}, L.V{4n}}, L.P{L.V{5n}, L.P{L.V{6n}, L.V{7n}}}}}, (hss, (hh, {==})))
      +bp = Nat.add(Exp.labs(y), bq)
      +hp : K.Yes(Nat.is_le(Out.labs(p), bp)) =
        pick.out.le(Te2.is_some.of2(y, ok), q, Cd.Exp.put(y, u, u, q), bp,
          L.le([Out.labs(q), Exp.labs(y), bq], [L.F{L.V{0n}, L.V{2n}}], L.V{0n}, L.P{L.V{1n}, L.V{2n}}, (hq, {==})),
          L.le([Out.labs(Cd.Exp.put(y, u, u, q)), Out.labs(q), Exp.labs(y), bq], [L.f.V4(),
             L.F{L.V{1n}, L.V{3n}}], L.V{0n}, L.P{L.V{2n}, L.V{3n}}, (exp.put.labs(y, u, u, q), (hq, {==}))))
      +bnd = Nat.add(Exp.labs(e), Out.labs(r))
      pick.out.le(Te2.is_some.of3(x), p, Cd.Exp.put(x, t, t, p), bnd,
        L.le([Out.labs(p), Exp.labs(x), Exp.labs(y), Test.labs(op), Exp.ref.labs(x), Exp.ref.labs(y), Exp.labs(a), Exp.labs(b), Out.labs(r)], [L.F{L.V{0n}, L.P{L.V{2n}, L.P{L.V{3n}, L.P{p.P(), L.P{L.V{6n}, L.P{L.V{7n}, L.V{8n}}}}}}}], L.V{0n}, L.P{L.P{L.V{3n}, L.P{p.P(), L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.V{6n}, L.V{7n}}}}}}, L.V{8n}}, (hp, {==})),
        L.le([Out.labs(Cd.Exp.put(x, t, t, p)), Out.labs(p), Exp.labs(x), Exp.labs(y), Test.labs(op), Exp.ref.labs(x), Exp.ref.labs(y), Exp.labs(a), Exp.labs(b), Out.labs(r)], [L.f.V4(),
           L.F{L.V{1n}, L.P{L.V{3n}, L.P{L.V{4n}, L.P{L.P{L.P{L.V{5n}, L.V{5n}}, L.V{6n}}, L.P{L.V{7n}, L.P{L.V{8n}, L.V{9n}}}}}}}], L.V{0n}, L.P{L.P{L.V{4n}, L.P{L.P{L.P{L.V{5n}, L.V{5n}}, L.V{6n}}, L.P{L.V{2n}, L.P{L.V{3n}, L.P{L.V{7n}, L.V{8n}}}}}}, L.V{9n}}, (exp.put.labs(x, t, t, p), (hp, {==}))))

def exp.need.labs(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out) ->
  K.Yes(Nat.is_le(Out.labs(Cd.Exp.need(e, ok, t, r)), Nat.add(Exp.labs(e), Out.labs(r)))):
  pick.out.le(Te2.is_some.of2(e, ok), r, Cd.Exp.put(e, t, t, r),
    Nat.add(Exp.labs(e), Out.labs(r)),
    L.le([Exp.labs(e), Out.labs(r)], Nil{}, L.V{1n}, L.P{L.V{0n}, L.V{1n}}, {==}),
    exp.put.labs(e, t, t, r))

def args.one.labs(+one: Ma.Op, +x: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out) ->
  K.Yes(Nat.is_le(Out.labs(Cd.Args.one(one, x, i, t, r)), Nat.add(Exp.arg.labs(x), Out.labs(r)))):
  -t1 = Nat.add(Nat.add(Exp.ref.labs(x), 0n), Out.labs(r))
  +o = Cd.Put(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r)
  +eo : {Out.labs(o) == t1 : Nat} =
    %exp.ref.labs(x, True{}, t) :
      {Out.labs(o) == Nat.add(Nat.add(_, 0n), Out.labs(r)) : Nat}
    put.labs(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r)
  +ho : K.Yes(Nat.is_le(Out.labs(o), add.labs3(x, r))) =
    %Equal.sym(Nat, Out.labs(o), t1, eo) :
      K.Yes(Nat.is_le(_, add.labs3(x, r)))
    L.le([Exp.ref.labs(x), Out.labs(r)], Nil{}, L.p.P14(), L.P{L.V{0n}, L.V{1n}}, {==})
  L.le([Out.labs(Cd.Exp.need(x, True{}, t, o)), Out.labs(o), Exp.labs(x), Exp.ref.labs(x), Out.labs(r)], [L.f.V4(),
     L.F{L.V{1n}, L.P{L.V{3n}, L.V{4n}}}], L.V{0n}, L.P{L.P{L.V{2n}, L.V{3n}}, L.V{4n}}, (exp.need.labs(x, True{}, t, o), (ho, {==})))

def args.two.labs(+two: Ma.Op, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out) ->
  K.Yes(Nat.is_le(Out.labs(Cd.Args.two(two, x, y, i, t, r)), Nat.add(Exp.arg.labs(x), Nat.add(Exp.arg.labs(y), Out.labs(r))))):
  +t1 = Cd.Exp.ref(x, True{}, t)
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  +o = Cd.Put(two, t1, Cd.Exp.ref(y, ok, u), i, r)
  +eo : {Out.labs(o) == add.labs(x, y, r) : Nat} =
    %exp.ref.labs(x, True{}, t) :
      {Out.labs(o) == Nat.add(Nat.add(_, Exp.ref.labs(y)), Out.labs(r)) : Nat}
    %exp.ref.labs(y, ok, u) :
      {Out.labs(o) == Nat.add(Nat.add(Ref.labs(t1), _), Out.labs(r)) : Nat}
    put.labs(two, t1, Cd.Exp.ref(y, ok, u), i, r)
  +ho : K.Yes(Nat.is_le(Out.labs(o), add.labs(x, y, r))) =
    %Equal.sym(Nat, Out.labs(o), add.labs(x, y, r), eo) :
      K.Yes(Nat.is_le(_, add.labs(x, y, r)))
    K.le.refl(add.labs(x, y, r))
  +ny = Cd.Exp.need(y, ok, u, o)
  L.le([Out.labs(Cd.Exp.need(x, True{}, t, ny)), Out.labs(ny), Out.labs(o), Exp.labs(x), Exp.ref.labs(x), Exp.labs(y), Exp.ref.labs(y), Out.labs(r)], [L.f.V5(),
     L.F{L.V{1n}, L.P{L.V{5n}, L.V{2n}}},
     L.F{L.V{2n}, L.P{L.P{L.V{4n}, L.V{6n}}, L.V{7n}}}], L.V{0n}, L.P{L.P{L.V{3n}, L.V{4n}}, L.P{L.P{L.V{5n}, L.V{6n}}, L.V{7n}}}, (exp.need.labs(x, True{}, t, ny), (exp.need.labs(y, ok, u, o), (ho, {==}))))

def jump.put.labs(es: List<&2, Nt.Exp>, +f: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out) ->
  K.Yes(Nat.is_le(Out.labs(Cd.Jump.put(es, f, i, t, r)), Nat.add(W32.labs(f), Nat.add(Exps.labs(es), Out.labs(r))))):
  match es:
    case Nil{}:
      %Equal.sym(Nat, Out.labs(Cd.Last(Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0n, f, r)),
        Nat.add(Nat.add(W32.labs(f), 0n), Out.labs(r)),
        last.labs(Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0n, f, r)) :
        K.Yes(Nat.is_le(_, Nat.add(W32.labs(f), Out.labs(r))))
      L.le([W32.labs(f), Out.labs(r)], es, L.p.P14(), L.P{L.V{0n}, L.V{1n}}, {==})
    case Con{+x, Nil{}}:
      -t1 = Nat.add(Nat.add(W32.labs(f), Nat.add(Exp.ref.labs(x), 0n)), Out.labs(r))
      +o = Te2.Last.jump_one(x, t, i, f, r)
      +eo : {Out.labs(o) == t1 : Nat} =
        %exp.ref.labs(x, False{}, t) :
          {Out.labs(o) == Nat.add(Nat.add(W32.labs(f), Nat.add(_, 0n)), Out.labs(r)) : Nat}
        last.labs(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r)
      +ho : K.Yes(Nat.is_le(Out.labs(o), Nat.add(W32.labs(f), add.labs3(x, r)))) =
        %Equal.sym(Nat, Out.labs(o), t1, eo) :
          K.Yes(Nat.is_le(_, Nat.add(W32.labs(f), add.labs3(x, r))))
        L.le([W32.labs(f), Exp.ref.labs(x), Out.labs(r)], Nil{}, L.P{L.P{L.V{0n}, L.P{L.V{1n}, L.C{0n}}}, L.V{2n}}, L.p.V(), {==})
      L.le([Out.labs(Cd.Exp.need(x, False{}, t, o)), Out.labs(o), W32.labs(f), Exp.labs(x), Exp.ref.labs(x), Out.labs(r)], [L.f.V5(),
         L.F{L.V{1n}, L.P{L.V{2n}, L.P{L.V{4n}, L.V{5n}}}}], L.V{0n}, L.P{L.V{2n}, L.P{L.P{L.P{L.V{3n}, L.V{4n}}, L.C{0n}}, L.V{5n}}}, (exp.need.labs(x, False{}, t, o), (ho, {==})))
    case Con{+x, Con{+y, Nil{}}}:
      -t2 = Nat.add(Nat.add(W32.labs(f), Nat.add(Exp.ref.labs(x), Exp.ref.labs(y))), Out.labs(r))
      +u = Cd.Exp.next(x, False{}, t)
      +o = Te2.Last.jump_two(x, t, y, u, i, f, r)
      +eo : {Out.labs(o) == t2 : Nat} =
        %exp.ref.labs(x, False{}, t) :
          {Out.labs(o) == Nat.add(Nat.add(W32.labs(f), Nat.add(_, Exp.ref.labs(y))), Out.labs(r)) : Nat}
        %exp.ref.labs(y, False{}, u) :
          {Out.labs(o) == Nat.add(Nat.add(W32.labs(f), Nat.add(Ref.labs(Cd.Exp.ref(x, False{}, t)), _)), Out.labs(r)) : Nat}
        last.labs(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r)
      +ho : K.Yes(Nat.is_le(Out.labs(o), Nat.add(W32.labs(f), add.labs(x, y, r)))) =
        %Equal.sym(Nat, Out.labs(o), t2, eo) :
          K.Yes(Nat.is_le(_, Nat.add(W32.labs(f), add.labs(x, y, r))))
        L.le([W32.labs(f), Exp.ref.labs(x), Exp.ref.labs(y), Out.labs(r)], Nil{}, L.P{L.p.V(), L.V{3n}}, L.P{L.V{0n}, L.p.P15()}, {==})
      +ny = Cd.Exp.need(y, False{}, u, o)
      L.le([Out.labs(Te2.need.of2(x, t, ny)), Out.labs(ny), Out.labs(o), W32.labs(f), Exp.labs(x), Exp.ref.labs(x), Exp.labs(y), Exp.ref.labs(y), Out.labs(r)], [L.F{L.V{0n}, L.P{L.V{4n}, L.V{1n}}},
         L.F{L.V{1n}, L.P{L.V{6n}, L.V{2n}}},
         L.F{L.V{2n}, L.P{L.V{3n}, L.P{L.P{L.V{5n}, L.V{7n}}, L.V{8n}}}}], L.V{0n}, L.P{L.V{3n}, L.P{L.P{L.P{L.V{4n}, L.V{5n}}, L.P{L.P{L.V{6n}, L.V{7n}}, L.C{0n}}}, L.V{8n}}}, (exp.need.labs(x, False{}, t, ny), (exp.need.labs(y, False{}, u, o), (ho, {==}))))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +j = Cd.Jump.put(Con{z, rest}, f, 2n+i, t, r)
      L.le([Out.labs(Cd.Args.two(Ma.Op.arg_two{}, x, y, i, t, j)), Out.labs(j), W32.labs(f), Exp.arg.labs(x), Exp.arg.labs(y), Exps.labs(Con{z, rest}), Out.labs(r)], [L.F{L.V{0n}, L.P{L.V{3n}, L.P{L.V{4n}, L.V{1n}}}},
         L.F{L.V{1n}, L.P{L.V{2n}, L.P{L.V{5n}, L.V{6n}}}}], L.V{0n}, L.P{L.V{2n}, L.P{L.p.V2(), L.V{6n}}}, (args.two.labs(Ma.Op.arg_two{}, x, y, i, t, j), (jump.put.labs(Con{z, rest}, f, 2n+i, t, r), {==})))

def goto.put.labs(es: List<&2, Nt.Exp>, +g: Nt.Exp, +n: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out) ->
  K.Yes(Nat.is_le(Out.labs(Cd.Goto.put(es, g, n, i, t, r)), Nat.add(W32.labs(n), Nat.add(Exp.arg.labs(g), Nat.add(Exps.labs(es), Out.labs(r)))))):
  match es:
    case Nil{}:
      -t1 = Nat.add(Nat.add(W32.labs(n), Nat.add(Exp.ref.labs(g), 0n)), Out.labs(r))
      +o = Te2.Last.goto(g, t, n, r)
      +eo : {Out.labs(o) == t1 : Nat} =
        %exp.ref.labs(g, False{}, t) :
          {Out.labs(o) == Nat.add(Nat.add(W32.labs(n), Nat.add(_, 0n)), Out.labs(r)) : Nat}
        last.labs(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n, r)
      +ho : K.Yes(Nat.is_le(Out.labs(o), Nat.add(W32.labs(n), add.labs3(g, r)))) =
        %Equal.sym(Nat, Out.labs(o), t1, eo) :
          K.Yes(Nat.is_le(_, Nat.add(W32.labs(n), add.labs3(g, r))))
        L.le([W32.labs(n), Exp.ref.labs(g), Out.labs(r)], es, L.P{L.P{L.V{0n}, L.P{L.V{1n}, L.C{0n}}}, L.V{2n}}, L.p.V(), {==})
      L.le([Out.labs(Cd.Exp.need(g, False{}, t, o)), Out.labs(o), W32.labs(n), Exp.labs(g), Exp.ref.labs(g), Out.labs(r)], [L.f.V5(),
         L.F{L.V{1n}, L.P{L.V{2n}, L.P{L.V{4n}, L.V{5n}}}}], L.V{0n}, L.P{L.V{2n}, L.P{L.P{L.V{3n}, L.V{4n}}, L.V{5n}}}, (exp.need.labs(g, False{}, t, o), (ho, {==})))
    case Con{+y, Nil{}}:
      -t2 = Nat.add(Nat.add(W32.labs(n), Nat.add(Exp.ref.labs(g), Exp.ref.labs(y))), Out.labs(r))
      +u = Cd.Exp.next(g, False{}, t)
      +o = Te2.Last.goto_one(g, t, y, u, i, n, r)
      +eo : {Out.labs(o) == t2 : Nat} =
        %exp.ref.labs(g, False{}, t) :
          {Out.labs(o) == Nat.add(Nat.add(W32.labs(n), Nat.add(_, Exp.ref.labs(y))), Out.labs(r)) : Nat}
        %exp.ref.labs(y, False{}, u) :
          {Out.labs(o) == Nat.add(Nat.add(W32.labs(n), Nat.add(Ref.labs(Cd.Exp.ref(g, False{}, t)), _)), Out.labs(r)) : Nat}
        last.labs(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n, r)
      +ho : K.Yes(Nat.is_le(Out.labs(o), Nat.add(W32.labs(n), add.labs(g, y, r)))) =
        %Equal.sym(Nat, Out.labs(o), t2, eo) :
          K.Yes(Nat.is_le(_, Nat.add(W32.labs(n), add.labs(g, y, r))))
        L.le([W32.labs(n), Exp.ref.labs(g), Exp.ref.labs(y), Out.labs(r)], Nil{}, L.P{L.p.V(), L.V{3n}}, L.P{L.V{0n}, L.p.P15()}, {==})
      +ny = Cd.Exp.need(y, False{}, u, o)
      L.le([Out.labs(Te2.need.of2(g, t, ny)), Out.labs(ny), Out.labs(o), W32.labs(n), Exp.labs(g), Exp.ref.labs(g), Exp.labs(y), Exp.ref.labs(y), Out.labs(r)], [L.F{L.V{0n}, L.P{L.V{4n}, L.V{1n}}},
         L.F{L.V{1n}, L.P{L.V{6n}, L.V{2n}}},
         L.F{L.V{2n}, L.P{L.V{3n}, L.P{L.P{L.V{5n}, L.V{7n}}, L.V{8n}}}}], L.V{0n}, L.P{L.V{3n}, L.P{L.P{L.V{4n}, L.V{5n}}, L.P{L.P{L.P{L.V{6n}, L.V{7n}}, L.C{0n}}, L.V{8n}}}}, (exp.need.labs(g, False{}, t, ny), (exp.need.labs(y, False{}, u, o), (ho, {==}))))
    case Con{+x, Con{+y, Nil{}}}:
      +gt = Cd.Goto.put(Con{y, Nil{}}, g, n, 1n+i, t, r)
      L.le([Out.labs(Cd.Args.one(Ma.Op.arg{}, x, i, t, gt)), Out.labs(gt), W32.labs(n), Exp.arg.labs(g), Exp.arg.labs(x), Exps.labs(Con{y, Nil{}}), Out.labs(r)], [L.F{L.V{0n}, L.P{L.V{4n}, L.V{1n}}},
         L.F{L.V{1n}, L.P{L.V{2n}, L.P{L.V{3n}, L.P{L.V{5n}, L.V{6n}}}}}], L.V{0n}, L.P{L.V{2n}, L.P{L.V{3n}, L.P{L.P{L.V{4n}, L.V{5n}}, L.V{6n}}}}, (args.one.labs(Ma.Op.arg{}, x, i, t, gt), (goto.put.labs(Con{y, Nil{}}, g, n, 1n+i, t, r), {==})))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +gt = Cd.Goto.put(Con{z, rest}, g, n, 2n+i, t, r)
      L.le([Out.labs(Cd.Args.two(Ma.Op.arg_two{}, x, y, i, t, gt)), Out.labs(gt), W32.labs(n), Exp.arg.labs(g), Exp.arg.labs(x), Exp.arg.labs(y), Exps.labs(Con{z, rest}), Out.labs(r)], [L.F{L.V{0n}, L.P{L.V{4n}, L.P{L.V{5n}, L.V{1n}}}},
         L.F{L.V{1n}, L.P{L.V{2n}, L.P{L.V{3n}, L.P{L.V{6n}, L.V{7n}}}}}], L.V{0n}, L.P{L.V{2n}, L.P{L.V{3n}, L.P{L.p.V5(), L.V{7n}}}}, (args.two.labs(Ma.Op.arg_two{}, x, y, i, t, gt), (goto.put.labs(Con{z, rest}, g, n, 2n+i, t, r), {==})))

def call.put.labs(es: List<&2, Nt.Exp>, +f: Cd.Ref, +d: Nat, +i: Nat, +t: Nat, +r: Cd.Out) ->
  K.Yes(Nat.is_le(Out.labs(Cd.Call.put(es, f, d, i, t, r)), Nat.add(Ref.labs(f), Nat.add(Exps.labs(es), Out.labs(r))))):
  match es:
    case Nil{}:
      +o = Te2.Last.call(f, d, r)
      +eo : {Out.labs(Cd.Out.uses(o, d)) == Nat.add(Ref.labs(f), Out.labs(r)) : Nat} =
        %last.labs(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r) : {Out.labs(Cd.Out.uses(o, d)) == _ : Nat}
        out.uses.labs(o, d)
      %Equal.sym(Nat, Out.labs(Cd.Out.uses(o, d)), Nat.add(Ref.labs(f), Out.labs(r)), eo) :
        K.Yes(Nat.is_le(_, Nat.add(Ref.labs(f), Out.labs(r))))
      K.le.refl(Nat.add(Ref.labs(f), Out.labs(r)))
    case Con{+x, Nil{}}:
      +l = Te2.Last.call_one(x, t, f, i, d, r)
      +o = Cd.Out.uses(l, d)
      +eo : {Out.labs(o) == Nat.add(Nat.add(Exp.ref.labs(x), Ref.labs(f)), Out.labs(r)) : Nat} =
        %exp.ref.labs(x, False{}, t) :
          {Out.labs(o) == Nat.add(Nat.add(_, Ref.labs(f)), Out.labs(r)) : Nat}
        %last.labs(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r) : {Out.labs(o) == _ : Nat}
        out.uses.labs(l, d)
      +ho : K.Yes(Nat.is_le(Out.labs(o), Nat.add(Nat.add(Exp.ref.labs(x), Ref.labs(f)), Out.labs(r)))) =
        %Equal.sym(Nat, Out.labs(o), Nat.add(Nat.add(Exp.ref.labs(x), Ref.labs(f)), Out.labs(r)), eo) :
          K.Yes(Nat.is_le(_, Nat.add(Nat.add(Exp.ref.labs(x), Ref.labs(f)), Out.labs(r))))
        K.le.refl(Nat.add(Nat.add(Exp.ref.labs(x), Ref.labs(f)), Out.labs(r)))
      L.le([Out.labs(Cd.Exp.need(x, False{}, t, o)), Out.labs(o), Ref.labs(f), Exp.labs(x), Exp.ref.labs(x), Out.labs(r)], [L.f.V5(),
         L.F{L.V{1n}, L.P{L.P{L.V{4n}, L.V{2n}}, L.V{5n}}}], L.V{0n}, L.P{L.V{2n}, L.P{L.P{L.P{L.V{3n}, L.V{4n}}, L.C{0n}}, L.V{5n}}}, (exp.need.labs(x, False{}, t, o), (ho, {==})))
    case Con{+x, Con{+y, Nil{}}}:
      +cl = Cd.Call.put(Con{y, Nil{}}, f, d, 1n+i, t, r)
      L.le([Out.labs(Cd.Args.one(Ma.Op.call_arg{}, x, i, t, cl)), Out.labs(cl), Ref.labs(f), Exp.arg.labs(x), Exps.labs(Con{y, Nil{}}), Out.labs(r)], [L.f.V5(),
         L.F{L.V{1n}, L.P{L.V{2n}, L.P{L.V{4n}, L.V{5n}}}}], L.V{0n}, L.P{L.V{2n}, L.P{L.P{L.V{3n}, L.V{4n}}, L.V{5n}}}, (args.one.labs(Ma.Op.call_arg{}, x, i, t, cl), (call.put.labs(Con{y, Nil{}}, f, d, 1n+i, t, r), {==})))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +cl = Cd.Call.put(Con{z, rest}, f, d, 2n+i, t, r)
      L.le([Out.labs(Cd.Args.two(Ma.Op.call_arg_two{}, x, y, i, t, cl)), Out.labs(cl), Ref.labs(f), Exp.arg.labs(x), Exp.arg.labs(y), Exps.labs(Con{z, rest}), Out.labs(r)], [L.F{L.V{0n}, L.P{L.V{3n}, L.P{L.V{4n}, L.V{1n}}}},
         L.F{L.V{1n}, L.P{L.V{2n}, L.P{L.V{5n}, L.V{6n}}}}], L.V{0n}, L.P{L.V{2n}, L.P{L.p.V2(), L.V{6n}}}, (args.two.labs(Ma.Op.call_arg_two{}, x, y, i, t, cl), (call.put.labs(Con{z, rest}, f, d, 2n+i, t, r), {==})))

def exps.need.labs(es: List<&2, Nt.Exp>, +t: Nat, +r: Cd.Out) ->
  K.Yes(Nat.is_le(Out.labs(Cd.Exps.need(es, t, r)), Nat.add(Exps.only.labs(es), Out.labs(r)))):
  match es:
    case Nil{}:
      K.le.refl(Out.labs(r))
    case Con{+e, +rest}:
      +nx = Cd.Exps.need(rest, Cd.Exp.next(e, False{}, t), r)
      L.le([Out.labs(Te2.need.of2(e, t, nx)), Out.labs(nx), Exp.labs(e), Exps.only.labs(rest), Out.labs(r)], [L.f.V4(),
         L.F{L.V{1n}, L.P{L.V{3n}, L.V{4n}}}], L.V{0n}, L.P{L.P{L.V{2n}, L.V{3n}}, L.V{4n}}, (exp.need.labs(e, False{}, t, nx), (exps.need.labs(rest, Cd.Exp.next(e, False{}, t), r), {==})))

def fields.put.labs(es: List<&2, Nt.Exp>, +i: Nat, +t: Nat, +r: Cd.Out) ->
  K.Yes(Nat.is_le(Out.labs(Cd.Fields.put(es, i, t, r)), Nat.add(Exps.refs.labs(es), Out.labs(r)))):
  match es:
    case Nil{}:
      K.le.refl(Out.labs(r))
    case Con{+x, Nil{}}:
      +t1 = Cd.Exp.ref(x, False{}, t)
      %Equal.sym(Nat, Out.labs(Cd.Put(Ma.Op.cell{}, t1, Cd.Ref.any{}, i, r)),
        Nat.add(Nat.add(Ref.labs(t1), 0n), Out.labs(r)),
        put.labs(Ma.Op.cell{}, t1, Cd.Ref.any{}, i, r)) :
        K.Yes(Nat.is_le(_, Nat.add(Nat.add(Exp.ref.labs(x), 0n), Out.labs(r))))
      %Equal.sym(Nat, Ref.labs(t1), Exp.ref.labs(x), exp.ref.labs(x, False{}, t)) :
        K.Yes(Nat.is_le(Nat.add(Nat.add(_, 0n), Out.labs(r)), Nat.add(Nat.add(Exp.ref.labs(x), 0n), Out.labs(r))))
      K.le.refl(Nat.add(Nat.add(Exp.ref.labs(x), 0n), Out.labs(r)))
    case Con{+x, Con{+y, +rest}}:
      +t4 = Cd.Exp.ref(x, False{}, t)
      -t2 = Nat.add(Nat.add(Exp.ref.labs(x), Nat.add(Exp.ref.labs(y), Exps.refs.labs(rest))), Out.labs(r))
      +u = Cd.Exp.next(x, False{}, t)
      +t3 = Cd.Exp.ref(y, False{}, u)
      +v = Cd.Exp.next(y, False{}, u)
      +fp = Cd.Fields.put(rest, 2n+i, v, r)
      %Equal.sym(Nat, Out.labs(Cd.Put(Ma.Op.cell_two{}, t4, t3, i, fp)),
        Nat.add(Nat.add(Ref.labs(t4), Ref.labs(t3)), Out.labs(fp)),
        put.labs(Ma.Op.cell_two{}, t4, t3, i, fp)) :
        K.Yes(Nat.is_le(_, t2))
      %Equal.sym(Nat, Ref.labs(t4), Exp.ref.labs(x), exp.ref.labs(x, False{}, t)) :
        K.Yes(Nat.is_le(Nat.add(Nat.add(_, Ref.labs(t3)), Out.labs(fp)), t2))
      %Equal.sym(Nat, Ref.labs(t3), Exp.ref.labs(y), exp.ref.labs(y, False{}, u)) :
        K.Yes(Nat.is_le(Nat.add(Nat.add(Exp.ref.labs(x), _), Out.labs(fp)), t2))
      L.le([Out.labs(fp), Exp.ref.labs(x), Exp.ref.labs(y), Exps.refs.labs(rest), Out.labs(r)], [L.F{L.V{0n}, L.P{L.V{3n}, L.V{4n}}}], L.P{L.P{L.V{1n}, L.V{2n}}, L.V{0n}}, L.P{L.p.V3(), L.V{4n}}, (fields.put.labs(rest, 2n+i, v, r), {==}))

def exps.split(es: List<&2, Nt.Exp>) -> {Nat.add(Exps.only.labs(es), Exps.refs.labs(es)) == Exps.labs(es) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      %exps.split(rest) : {Nat.add(Nat.add(Exp.labs(e), Exps.only.labs(rest)), Nat.add(Exp.ref.labs(e), Exps.refs.labs(rest))) == Nat.add(Nat.add(Exp.labs(e), Exp.ref.labs(e)), _) : Nat}
      L.eq([Exp.labs(e), Exps.only.labs(rest), Exp.ref.labs(e), Exps.refs.labs(rest)], [], L.p.P11(), L.P{L.P{L.V{0n}, L.V{2n}}, L.P{L.V{1n}, L.V{3n}}}, {==})

def cell.fields.gen(+es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out) ->
  K.Yes(Nat.is_le(Out.labs(Te2.need.put(es, i, r)), Nat.add(Exps.labs(es), Out.labs(r)))):
  +fp = Cd.Fields.put(es, 0n, i, r)
  %exps.split(es) : K.Yes(Nat.is_le(Out.labs(Cd.Exps.need(es, i, fp)), Nat.add(_, Out.labs(r))))
  L.le([Out.labs(Cd.Exps.need(es, i, fp)), Out.labs(fp), Exps.only.labs(es), Exps.refs.labs(es), Out.labs(r)], [L.f.V4(),
     L.F{L.V{1n}, L.P{L.V{3n}, L.V{4n}}}], L.V{0n}, L.P{L.P{L.V{2n}, L.V{3n}}, L.V{4n}}, (exps.need.labs(es, i, fp), (fields.put.labs(es, 0n, i, r), {==})))

def cell.fields.two(+x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out) ->
  K.Yes(Nat.is_le(Out.labs(Cd.Exp.need(x, True{}, i, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, i), Cd.Exp.next(x, True{}, i),
    Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Te.ref.ok2(y, x, i), 0n, r)))),
    Nat.add(Exps.labs([x, y]), Out.labs(r)))):
  L.le([Out.labs(Cd.Args.two(Ma.Op.cell_two{}, x, y, 0n, i, r)), Exp.arg.labs(x), Exp.arg.labs(y), Out.labs(r)], [L.F{L.V{0n}, L.p.V3()}], L.V{0n}, L.P{L.P{L.V{1n}, L.P{L.V{2n}, L.C{0n}}}, L.V{3n}}, (args.two.labs(Ma.Op.cell_two{}, x, y, 0n, i, r), {==}))

def ins.code.labs(c: Nt.Ins, +n: Nat, +r: Cd.Out) ->
  K.Yes(Nat.is_le(Out.labs(Cd.Ins.code(c, n, r)), Nat.add(Ins.labs(c), Out.labs(r)))):
  match c:
    case Nt.Ins.let{+e, +d}:
      +cd = Cd.Ins.code(d, 1n+n, r)
      L.le([Out.labs(Cd.Exp.put(e, n, n, cd)), Out.labs(cd), Exp.labs(e), Ins.labs(d), Out.labs(r)], [L.f.V4(),
         L.F{L.V{1n}, L.P{L.V{3n}, L.V{4n}}}], L.V{0n}, L.P{L.P{L.V{2n}, L.V{3n}}, L.V{4n}}, (exp.put.labs(e, n, n, cd), (ins.code.labs(d, 1n+n, r), {==})))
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
      +hss : K.Yes(Nat.is_le(Steps.labs(ss), Nat.add(Test.labs(o), add.labs5(x, y)))) =
        %exp.ref.labs(x, True{}, n) :
          K.Yes(Nat.is_le(Steps.labs(ss), Nat.add(Test.labs(o), Nat.add(Nat.add(_, _), Exp.ref.labs(y)))))
        %exp.ref.labs(y, ok, u) :
          K.Yes(Nat.is_le(Steps.labs(ss), Nat.add(Test.labs(o), Nat.add(add.labs6(rx), _))))
        test.steps.labs(o, rx, ry)
      +hst : K.Yes(Nat.is_le(Out.labs(st), Nat.add(Steps.labs(ss), Out.labs(h)))) =
        %Equal.sym(Nat, Out.labs(st), Nat.add(Steps.labs(ss), Out.labs(h)), steps.put.labs(ss, Cd.Out.count(h), Cd.Out.count(m), h)) :
          K.Yes(Nat.is_le(_, Nat.add(Steps.labs(ss), Out.labs(h))))
        K.le.refl(Nat.add(Steps.labs(ss), Out.labs(h)))
      +hhm : K.Yes(Nat.is_le(Out.labs(st), Nat.add(Test.labs(o), Nat.add(add.labs5(x, y),
        Nat.add(Ins.labs(a), Nat.add(Ins.labs(b), Out.labs(r))))))) =
        L.le([Out.labs(st), Steps.labs(ss), Out.labs(h), Out.labs(m), Test.labs(o), Exp.ref.labs(x), Exp.ref.labs(y), Ins.labs(a), Ins.labs(b), Out.labs(r)], [L.f.V2(),
           L.F{L.V{1n}, L.P{L.V{4n}, L.P{L.P{L.V{5n}, L.V{5n}}, L.V{6n}}}},
           L.F{L.V{2n}, L.P{L.V{7n}, L.V{3n}}},
           L.F{L.V{3n}, L.P{L.V{8n}, L.V{9n}}}], L.V{0n}, L.P{L.V{4n}, L.P{L.P{L.P{L.V{5n}, L.V{5n}}, L.V{6n}}, L.P{L.V{7n}, L.P{L.V{8n}, L.V{9n}}}}}, (hst, (hss, (ins.code.labs(a, n, m), (ins.code.labs(b, n, r), {==})))))
      L.le([Out.labs(Cd.Exp.need(x, True{}, n, ny)), Out.labs(ny), Out.labs(st), Test.labs(o), Exp.ref.labs(x), Exp.ref.labs(y), Exp.labs(x), Exp.labs(y), Ins.labs(a), Ins.labs(b), Out.labs(r)], [L.F{L.V{0n}, L.P{L.V{6n}, L.V{1n}}},
         L.F{L.V{1n}, L.P{L.V{7n}, L.V{2n}}},
         L.F{L.V{2n}, L.P{L.V{3n}, L.P{p.P(), L.P{L.V{8n}, L.P{L.V{9n}, L.V{10n}}}}}}], L.V{0n}, L.P{L.P{L.V{3n}, L.P{p.P(), L.P{L.V{6n}, L.P{L.V{7n}, L.P{L.V{8n}, L.V{9n}}}}}}, L.V{10n}}, (exp.need.labs(x, True{}, n, ny), (exp.need.labs(y, ok, u, st), (hhm, {==}))))
    case Nt.Ins.cell{+t, +es, +d}:
      +cd = Cd.Ins.code(d, 1n+n, r)
      L.le([Out.labs(Cd.Cell.put(t, es, n, cd)), Out.labs(cd), Cell.labs(t), Exps.labs(es), Ins.labs(d), Out.labs(r)], [L.F{L.V{0n}, L.P{L.V{2n}, L.P{L.V{3n}, L.V{1n}}}},
         L.F{L.V{1n}, L.P{L.V{4n}, L.V{5n}}}], L.V{0n}, L.P{L.p.V6(), L.V{5n}}, ((+hd : Cd.Ref = Cd.Ref.const{Te2.k.Low8(es), Te.high.of2(t)}; +o = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(t), 0), hd, n, cd); +eo : {Out.labs(o) == Nat.add(Cell.labs(t), Out.labs(cd)) : Nat} = %ptr.high.labs(t, False{}, True{}) : {Out.labs(o) == Nat.add(_, Out.labs(cd)) : Nat}; give.labs(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(t), 0), hd, n, cd); +ho : K.Yes(Nat.is_le(Out.labs(o), Nat.add(Cell.labs(t), Out.labs(cd)))) = %Equal.sym(Nat, Out.labs(o), Nat.add(Cell.labs(t), Out.labs(cd)), eo) : K.Yes(Nat.is_le(_, Nat.add(Cell.labs(t), Out.labs(cd)))); K.le.refl(Nat.add(Cell.labs(t), Out.labs(cd))); L.le([Out.labs(Cd.Cell.fields(t, es, n, o)), Out.labs(o), Cell.labs(t), Exps.labs(es), Out.labs(cd)], [L.f.V5(), L.F{L.V{1n}, L.P{L.V{2n}, L.V{4n}}}], L.V{0n}, L.p.V6(), ({\{Nt.Cell.pair: \{Bk.Quan.Q0: \{Con: +x => \{Con: +y => \{Nil: (+u = Cd.Exp.next(x, False{}, n); +o1 = Te2.Put.store(x, n, o); +o2 = Te2.Put.cell(y, u, o1); +eo1 : {Out.labs(o1) == add.labs3(x, o) : Nat} = %exp.ref.labs(x, False{}, n) : {Out.labs(o1) == Nat.add(_, Out.labs(o)) : Nat} put.labs(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, n), 0n, o); +eo2 : {Out.labs(o2) == Nat.add(Nat.add(Exp.ref.labs(y), 0n), add.labs3(x, o)) : Nat} = %exp.ref.labs(y, True{}, u) : {Out.labs(o2) == Nat.add(Nat.add(_, 0n), add.labs3(x, o)) : Nat} %eo1 : {Out.labs(o2) == Nat.add(Nat.add(Ref.labs(Cd.Exp.ref(y, True{}, u)), 0n), _) : Nat} put.labs(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, o1); +ho2 : K.Yes(Nat.is_le(Out.labs(o2), Nat.add(Exp.ref.labs(y), add.labs3(x, o)))) = %Equal.sym(Nat, Out.labs(o2), Nat.add(Nat.add(Exp.ref.labs(y), 0n), add.labs3(x, o)), eo2) : K.Yes(Nat.is_le(_, Nat.add(Exp.ref.labs(y), add.labs3(x, o)))) L.le([Exp.ref.labs(y), Exp.ref.labs(x), Out.labs(o)], Nil{}, L.P{L.P{L.V{0n}, L.C{0n}}, L.P{L.V{1n}, L.V{2n}}}, L.p.V(), {==}); +ny = Cd.Exp.need(y, True{}, u, o2); L.le([Out.labs(Te2.need.of2(x, n, ny)), Out.labs(ny), Out.labs(o2), Exp.labs(x), Exp.ref.labs(x), Exp.labs(y), Exp.ref.labs(y), Out.labs(o)], [L.f.V5(), L.F{L.V{1n}, L.P{L.V{5n}, L.V{2n}}}, L.F{L.V{2n}, L.P{L.V{6n}, L.P{L.V{4n}, L.V{7n}}}}], L.V{0n}, L.P{L.P{L.P{L.V{3n}, L.V{4n}}, L.P{L.P{L.V{5n}, L.V{6n}}, L.C{0n}}}, L.V{7n}}, (exp.need.labs(x, False{}, n, ny), (exp.need.labs(y, True{}, u, o2), (ho2, {==}))))); \{Con: z => rest => cell.fields.gen(Con{x, Con{y, Con{z, rest}}}, n, o); \{}}}; \{Nil: cell.fields.gen([x], n, o); \{}}}; \{Nil: K.le.refl(Out.labs(o)); \{}}}; \{Bk.Quan.Q1: \{Con: +x => \{Con: +y => \{Nil: cell.fields.two(x, y, n, o); \{Con: z => rest => cell.fields.gen(Con{x, Con{y, Con{z, rest}}}, n, o); \{}}}; \{Nil: cell.fields.gen([x], n, o); \{}}}; \{Nil: K.le.refl(Out.labs(o)); \{}}}; \{Bk.Quan.Q2: \{Con: +x => \{Con: +y => \{Nil: cell.fields.two(x, y, n, o); \{Con: z => rest => cell.fields.gen(Con{x, Con{y, Con{z, rest}}}, n, o); \{}}}; \{Nil: cell.fields.gen([x], n, o); \{}}}; \{Nil: K.le.refl(Out.labs(o)); \{}}}; \{}}}}; \{Nt.Cell.ctor: _ => _ => \{Con: +x => \{Con: +y => \{Nil: cell.fields.two(x, y, n, o); \{Con: z => rest => cell.fields.gen(Con{x, Con{y, Con{z, rest}}}, n, o); \{}}}; \{Nil: cell.fields.gen([x], n, o); \{}}}; \{Nil: K.le.refl(Out.labs(o)); \{}}}; \{Nt.Cell.con: \{Con: +x => \{Con: +y => \{Nil: cell.fields.two(x, y, n, o); \{Con: z => rest => cell.fields.gen(Con{x, Con{y, Con{z, rest}}}, n, o); \{}}}; \{Nil: cell.fields.gen([x], n, o); \{}}}; \{Nil: K.le.refl(Out.labs(o)); \{}}}; \{Nt.Cell.fun: \{Con: +x => \{Con: +y => \{Nil: cell.fields.two(x, y, n, o); \{Con: z => rest => cell.fields.gen(Con{x, Con{y, Con{z, rest}}}, n, o); \{}}}; \{Nil: cell.fields.gen([x], n, o); \{}}}; \{Nil: K.le.refl(Out.labs(o)); \{}}}; \{Nt.Cell.exp: \{Con: +x => \{Con: +y => \{Nil: cell.fields.two(x, y, n, o); \{Con: z => rest => cell.fields.gen(Con{x, Con{y, Con{z, rest}}}, n, o); \{}}}; \{Nil: cell.fields.gen([x], n, o); \{}}}; \{Nil: K.le.refl(Out.labs(o)); \{}}}; \{Nt.Cell.frame: \{Con: +x => \{Con: +y => \{Nil: cell.fields.two(x, y, n, o); \{Con: z => rest => cell.fields.gen(Con{x, Con{y, Con{z, rest}}}, n, o); \{}}}; \{Nil: cell.fields.gen([x], n, o); \{}}}; \{Nil: K.le.refl(Out.labs(o)); \{}}}; \{}}}}}}} : @ty2: Nt.Cell -> @es2: List<&2, Nt.Exp> -> K.Yes(Nat.is_le(Out.labs(Cd.Cell.fields(ty2, es2, n, o)), Nat.add(Exps.labs(es2), Out.labs(o))))}(t, es), (ho, {==})))), (ins.code.labs(d, 1n+n, r), {==})))
    case Nt.Ins.call{+u, +es, +d}:
      +cd = Cd.Ins.code(d, 1n+n, r)
      +rf : Cd.Ref = Te.const.fn(u)
      L.le([Out.labs(Cd.Call.put(es, rf, n, 0n, n, cd)), Out.labs(cd), Exps.labs(es), Ins.labs(d), Out.labs(r)], [L.f.V4(),
         L.F{L.V{1n}, L.P{L.V{3n}, L.V{4n}}}], L.V{0n}, L.P{L.P{L.V{2n}, L.V{3n}}, L.V{4n}}, (call.put.labs(es, rf, n, 0n, n, cd), (ins.code.labs(d, 1n+n, r), {==})))
    case Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +rx = Cd.Exp.ref(x, True{}, n)
      +ry = Cd.Exp.ref(y, ok, u)
      +q = Cd.Ins.code(d, 1n+n, r)
      +p0 = Te.Put.return(q)
      +t0 = Te.Test.eq(n, q, p0)
      +rf : Cd.Ref = Te.const.fn(f)
      +m = Cd.Call.put(es, rf, n, 0n, n, t0)
      +gm = Cd.Go(Cd.Out.count(q), m)
      +h = Cd.Exp.put(a, n, n, gm)
      +ss = Cd.Test.steps(o, rx, ry)
      +st = Cd.Steps.put(ss, Cd.Out.count(h), Cd.Out.count(m), h)
      +ny = Cd.Exp.need(y, ok, u, st)
      +et0 : {Out.labs(t0) == Out.labs(q) : Nat} =
        %put.labs(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q) : {Out.labs(t0) == _ : Nat}
        test.labs(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q), p0)
      +hm0 : K.Yes(Nat.is_le(Out.labs(m), Nat.add(Exps.labs(es), Out.labs(q)))) =
        %et0 : K.Yes(Nat.is_le(Out.labs(m), Nat.add(Exps.labs(es), _)))
        call.put.labs(es, rf, n, 0n, n, t0)
      +hh0 : K.Yes(Nat.is_le(Out.labs(h), Nat.add(Exp.labs(a), Out.labs(m)))) =
        %go.labs(Cd.Out.count(q), m) : K.Yes(Nat.is_le(Out.labs(h), Nat.add(Exp.labs(a), _)))
        exp.put.labs(a, n, n, gm)
      +hss : K.Yes(Nat.is_le(Steps.labs(ss), Nat.add(Test.labs(o), add.labs5(x, y)))) =
        %exp.ref.labs(x, True{}, n) :
          K.Yes(Nat.is_le(Steps.labs(ss), Nat.add(Test.labs(o), Nat.add(Nat.add(_, _), Exp.ref.labs(y)))))
        %exp.ref.labs(y, ok, u) :
          K.Yes(Nat.is_le(Steps.labs(ss), Nat.add(Test.labs(o), Nat.add(add.labs6(rx), _))))
        test.steps.labs(o, rx, ry)
      +hst : K.Yes(Nat.is_le(Out.labs(st), Nat.add(Steps.labs(ss), Out.labs(h)))) =
        %Equal.sym(Nat, Out.labs(st), Nat.add(Steps.labs(ss), Out.labs(h)), steps.put.labs(ss, Cd.Out.count(h), Cd.Out.count(m), h)) :
          K.Yes(Nat.is_le(_, Nat.add(Steps.labs(ss), Out.labs(h))))
        K.le.refl(Nat.add(Steps.labs(ss), Out.labs(h)))
      +hh : K.Yes(Nat.is_le(Out.labs(h), Nat.add(Exp.labs(a), Nat.add(Exps.labs(es), Nat.add(Ins.labs(d), Out.labs(r)))))) =
        L.le([Out.labs(h), Out.labs(m), Out.labs(q), Exp.labs(a), Exps.labs(es), Ins.labs(d), Out.labs(r)], [L.f.V5(),
           L.F{L.V{1n}, L.P{L.V{4n}, L.V{2n}}},
           L.F{L.V{2n}, L.P{L.V{5n}, L.V{6n}}}], L.V{0n}, L.P{L.V{3n}, L.p.V5()}, (hh0, (hm0, (ins.code.labs(d, 1n+n, r), {==}))))
      +bh = Nat.add(Exp.labs(a), Nat.add(Exps.labs(es), Nat.add(Ins.labs(d), Out.labs(r))))
      +hst2 : K.Yes(Nat.is_le(Out.labs(st), Nat.add(Test.labs(o), Nat.add(add.labs5(x, y), bh)))) =
        L.le([Out.labs(st), Steps.labs(ss), Out.labs(h), Test.labs(o), Exp.ref.labs(x), Exp.ref.labs(y), bh], [L.f.V2(),
           L.F{L.V{1n}, L.P{L.V{3n}, p.P()}},
           L.F{L.V{2n}, L.V{6n}}], L.V{0n}, L.P{L.V{3n}, L.P{p.P(), L.V{6n}}}, (hst, (hss, (hh, {==}))))
      L.le([Out.labs(Cd.Exp.need(x, True{}, n, ny)), Out.labs(ny), Out.labs(st), Test.labs(o), Exp.ref.labs(x), Exp.ref.labs(y), Exp.labs(x), Exp.labs(y), Exp.labs(a), Exps.labs(es), Ins.labs(d), Out.labs(r)], [L.F{L.V{0n}, L.P{L.V{6n}, L.V{1n}}},
         L.F{L.V{1n}, L.P{L.V{7n}, L.V{2n}}},
         L.F{L.V{2n}, L.P{L.V{3n}, L.P{p.P(), L.P{L.V{8n}, L.P{L.V{9n}, L.P{L.V{10n}, L.V{11n}}}}}}}], L.V{0n}, L.P{L.P{L.V{3n}, L.P{p.P(), L.P{L.V{6n}, L.P{L.V{7n}, L.P{L.V{8n}, L.P{L.V{9n}, L.V{10n}}}}}}}, L.V{11n}}, (exp.need.labs(x, True{}, n, ny), (exp.need.labs(y, ok, u, st), (hst2, {==}))))
    case Nt.Ins.store{+a, +i, +e, +d}:
      +t1 = Cd.Exp.ref(a, False{}, n)
      +u = Cd.Exp.next(a, False{}, n)
      +cd = Cd.Ins.code(d, n, r)
      +p = Cd.Put(Ma.Op.store{}, t1, Cd.Exp.ref(e, True{}, u), i, cd)
      +ne = Cd.Exp.need(e, True{}, u, p)
      +ep : {Out.labs(p) == add.labs(a, e, cd) : Nat} =
        %exp.ref.labs(a, False{}, n) :
          {Out.labs(p) == Nat.add(Nat.add(_, Exp.ref.labs(e)), Out.labs(cd)) : Nat}
        %exp.ref.labs(e, True{}, u) :
          {Out.labs(p) == Nat.add(Nat.add(Ref.labs(t1), _), Out.labs(cd)) : Nat}
        put.labs(Ma.Op.store{}, t1, Cd.Exp.ref(e, True{}, u), i, cd)
      +hp : K.Yes(Nat.is_le(Out.labs(p), add.labs(a, e, cd))) =
        %Equal.sym(Nat, Out.labs(p), add.labs(a, e, cd), ep) :
          K.Yes(Nat.is_le(_, add.labs(a, e, cd)))
        K.le.refl(add.labs(a, e, cd))
      L.le([Out.labs(Te2.need.of2(a, n, ne)), Out.labs(ne), Out.labs(p), Out.labs(cd), Exp.labs(a), Exp.ref.labs(a), Exp.labs(e), Exp.ref.labs(e), Ins.labs(d), Out.labs(r)], [L.F{L.V{0n}, L.P{L.V{4n}, L.V{1n}}},
         L.F{L.V{1n}, L.P{L.V{6n}, L.V{2n}}},
         L.F{L.V{2n}, L.P{L.P{L.V{5n}, L.V{7n}}, L.V{3n}}},
         L.F{L.V{3n}, L.P{L.V{8n}, L.V{9n}}}], L.V{0n}, L.P{L.P{L.P{L.V{4n}, L.V{5n}}, L.P{L.P{L.V{6n}, L.V{7n}}, L.V{8n}}}, L.V{9n}}, (exp.need.labs(a, False{}, n, ne), (exp.need.labs(e, True{}, u, p), (hp, (ins.code.labs(d, n, r), {==})))))
    case Nt.Ins.set{+i, +e, +d}:
      +cd = Cd.Ins.code(d, n, r)
      +p = Cd.Reg.put(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, n), cd)
      +ep : {Out.labs(p) == add.labs3(e, cd) : Nat} =
        %exp.ref.labs(e, True{}, n) :
          {Out.labs(p) == Nat.add(_, Out.labs(cd)) : Nat}
        reg.put.labs(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, n), cd)
      +hp : K.Yes(Nat.is_le(Out.labs(p), add.labs3(e, cd))) =
        %Equal.sym(Nat, Out.labs(p), add.labs3(e, cd), ep) :
          K.Yes(Nat.is_le(_, add.labs3(e, cd)))
        K.le.refl(add.labs3(e, cd))
      L.le([Out.labs(Cd.Exp.need(e, True{}, n, p)), Out.labs(p), Out.labs(cd), Exp.labs(e), Exp.ref.labs(e), Ins.labs(d), Out.labs(r)], [L.f.V5(),
         L.F{L.V{1n}, L.P{L.V{4n}, L.V{2n}}},
         L.F{L.V{2n}, L.P{L.V{5n}, L.V{6n}}}], L.V{0n}, L.P{L.P{L.P{L.V{3n}, L.V{4n}}, L.V{5n}}, L.V{6n}}, (exp.need.labs(e, True{}, n, p), (hp, (ins.code.labs(d, n, r), {==}))))
    case Nt.Ins.put{+a, +x, +e, +d}:
      +t2 = Cd.Exp.ref(a, True{}, n)
      +u = Cd.Exp.next(a, True{}, n)
      +ok = Cd.Exp.ok2(a, True{}, n)
      +cd = Cd.Ins.code(d, n, r)
      +p1 = Te.Put.put(n, e, cd)
      +ne = Cd.Exp.need(e, True{}, 1n+n, p1)
      +g1 = Cd.Give(Ma.Op.add{}, t2, Cd.Exp.ref(x, ok, u), n, ne)
      +nx = Cd.Exp.need(x, ok, u, g1)
      +ep1 : {Out.labs(p1) == add.labs3(e, cd) : Nat} =
        %exp.ref.labs(e, True{}, 1n+n) :
          {Out.labs(p1) == Nat.add(_, Out.labs(cd)) : Nat}
        put.labs(Ma.Op.put{}, Cd.Ref.local{n}, Cd.Exp.ref(e, True{}, 1n+n), 0n, cd)
      +hp1 : K.Yes(Nat.is_le(Out.labs(p1), add.labs3(e, cd))) =
        %Equal.sym(Nat, Out.labs(p1), add.labs3(e, cd), ep1) :
          K.Yes(Nat.is_le(_, add.labs3(e, cd)))
        K.le.refl(add.labs3(e, cd))
      +hne : K.Yes(Nat.is_le(Out.labs(ne), Nat.add(Exp.arg.labs(e), Nat.add(Ins.labs(d), Out.labs(r))))) =
        L.le([Out.labs(ne), Out.labs(p1), Out.labs(cd), Exp.labs(e), Exp.ref.labs(e), Ins.labs(d), Out.labs(r)], [L.f.V5(),
           L.F{L.V{1n}, L.P{L.V{4n}, L.V{2n}}},
           L.F{L.V{2n}, L.P{L.V{5n}, L.V{6n}}}], L.V{0n}, L.P{L.P{L.V{3n}, L.V{4n}}, L.P{L.V{5n}, L.V{6n}}}, (exp.need.labs(e, True{}, 1n+n, p1), (hp1, (ins.code.labs(d, n, r), {==}))))
      +eg1 : {Out.labs(g1) == add.labs(a, x, ne) : Nat} =
        %exp.ref.labs(a, True{}, n) :
          {Out.labs(g1) == Nat.add(Nat.add(_, Exp.ref.labs(x)), Out.labs(ne)) : Nat}
        %exp.ref.labs(x, ok, u) :
          {Out.labs(g1) == Nat.add(Nat.add(Ref.labs(t2), _), Out.labs(ne)) : Nat}
        give.labs(Ma.Op.add{}, t2, Cd.Exp.ref(x, ok, u), n, ne)
      +hg1 : K.Yes(Nat.is_le(Out.labs(g1), add.labs(a, x, ne))) =
        %Equal.sym(Nat, Out.labs(g1), add.labs(a, x, ne), eg1) :
          K.Yes(Nat.is_le(_, add.labs(a, x, ne)))
        K.le.refl(add.labs(a, x, ne))
      L.le([Out.labs(Cd.Exp.need(a, True{}, n, nx)), Out.labs(nx), Out.labs(g1), Out.labs(ne), Exp.labs(a), Exp.ref.labs(a), Exp.labs(x), Exp.ref.labs(x), Exp.arg.labs(e), Ins.labs(d), Out.labs(r)], [L.F{L.V{0n}, L.P{L.V{4n}, L.V{1n}}},
         L.F{L.V{1n}, L.P{L.V{6n}, L.V{2n}}},
         L.F{L.V{2n}, L.P{L.P{L.V{5n}, L.V{7n}}, L.V{3n}}},
         L.F{L.V{3n}, L.P{L.V{8n}, L.P{L.V{9n}, L.V{10n}}}}], L.V{0n}, L.P{L.P{L.P{L.V{4n}, L.V{5n}}, L.P{L.P{L.V{6n}, L.V{7n}}, L.P{L.V{8n}, L.V{9n}}}}, L.V{10n}}, (exp.need.labs(a, True{}, n, nx), (exp.need.labs(x, ok, u, g1), (hg1, (hne, {==})))))
    case Nt.Ins.grow{+e, +d}:
      +cd = Cd.Ins.code(d, 1n+n, r)
      +gr = Cd.Grow.put(1, Cd.Exp.ref(e, False{}, n), n, 1n+n, cd)
      +egr : {Out.labs(gr) == Nat.add(add.labs2(e), Out.labs(cd)) : Nat} =
        %exp.ref.labs(e, False{}, n) :
          {Out.labs(gr) == Nat.add(Nat.add(_, _), Out.labs(cd)) : Nat}
        grow.put.labs(1, Cd.Exp.ref(e, False{}, n), n, 1n+n, cd)
      +hgr : K.Yes(Nat.is_le(Out.labs(gr), Nat.add(add.labs2(e), Out.labs(cd)))) =
        %Equal.sym(Nat, Out.labs(gr), Nat.add(add.labs2(e), Out.labs(cd)), egr) :
          K.Yes(Nat.is_le(_, Nat.add(add.labs2(e), Out.labs(cd))))
        K.le.refl(Nat.add(add.labs2(e), Out.labs(cd)))
      L.le([Out.labs(Te2.need.of2(e, n, gr)), Out.labs(gr), Out.labs(cd), Exp.labs(e), Exp.ref.labs(e), Ins.labs(d), Out.labs(r)], [L.f.V5(),
         L.F{L.V{1n}, L.P{L.P{L.V{4n}, L.V{4n}}, L.V{2n}}},
         L.F{L.V{2n}, L.P{L.V{5n}, L.V{6n}}}], L.V{0n}, L.P{L.P{L.V{3n}, p.P()}, L.V{6n}}, (exp.need.labs(e, False{}, n, gr), (hgr, (ins.code.labs(d, 1n+n, r), {==}))))
    case Nt.Ins.flat_get{+e, +d}:
      +cd = Cd.Ins.code(d, 1n+n, r)
      -t3 = Nat.add(Nat.add(Exp.ref.labs(e), 0n), Out.labs(cd))
      +p = Cd.Give(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, n, cd)
      +ep : {Out.labs(p) == t3 : Nat} =
        %exp.ref.labs(e, True{}, n) :
          {Out.labs(p) == Nat.add(Nat.add(_, 0n), Out.labs(cd)) : Nat}
        give.labs(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, n, cd)
      +hp : K.Yes(Nat.is_le(Out.labs(p), add.labs3(e, cd))) =
        %Equal.sym(Nat, Out.labs(p), t3, ep) :
          K.Yes(Nat.is_le(_, add.labs3(e, cd)))
        L.le([Exp.ref.labs(e), Out.labs(cd)], Nil{}, L.p.P14(), L.P{L.V{0n}, L.V{1n}}, {==})
      L.le([Out.labs(Cd.Exp.need(e, True{}, n, p)), Out.labs(p), Out.labs(cd), Exp.labs(e), Exp.ref.labs(e), Ins.labs(d), Out.labs(r)], [L.f.V5(),
         L.F{L.V{1n}, L.P{L.V{4n}, L.V{2n}}},
         L.F{L.V{2n}, L.P{L.V{5n}, L.V{6n}}}], L.V{0n}, L.P{L.P{L.P{L.V{3n}, L.V{4n}}, L.V{5n}}, L.V{6n}}, (exp.need.labs(e, True{}, n, p), (hp, (ins.code.labs(d, 1n+n, r), {==}))))
    case Nt.Ins.flat_set{+a, +e, +d}:
      +t4 = Cd.Exp.ref(a, True{}, n)
      +u = Cd.Exp.next(a, True{}, n)
      +ok = Cd.Exp.ok2(a, True{}, n)
      +cd = Cd.Ins.code(d, n, r)
      +p = Cd.Put(Ma.Op.flat_set{}, t4, Cd.Exp.ref(e, ok, u), 0n, cd)
      +ne = Cd.Exp.need(e, ok, u, p)
      +ep : {Out.labs(p) == add.labs(a, e, cd) : Nat} =
        %exp.ref.labs(a, True{}, n) :
          {Out.labs(p) == Nat.add(Nat.add(_, Exp.ref.labs(e)), Out.labs(cd)) : Nat}
        %exp.ref.labs(e, ok, u) :
          {Out.labs(p) == Nat.add(Nat.add(Ref.labs(t4), _), Out.labs(cd)) : Nat}
        put.labs(Ma.Op.flat_set{}, t4, Cd.Exp.ref(e, ok, u), 0n, cd)
      +hp : K.Yes(Nat.is_le(Out.labs(p), add.labs(a, e, cd))) =
        %Equal.sym(Nat, Out.labs(p), add.labs(a, e, cd), ep) :
          K.Yes(Nat.is_le(_, add.labs(a, e, cd)))
        K.le.refl(add.labs(a, e, cd))
      L.le([Out.labs(Cd.Exp.need(a, True{}, n, ne)), Out.labs(ne), Out.labs(p), Out.labs(cd), Exp.labs(a), Exp.ref.labs(a), Exp.labs(e), Exp.ref.labs(e), Ins.labs(d), Out.labs(r)], [L.F{L.V{0n}, L.P{L.V{4n}, L.V{1n}}},
         L.F{L.V{1n}, L.P{L.V{6n}, L.V{2n}}},
         L.F{L.V{2n}, L.P{L.P{L.V{5n}, L.V{7n}}, L.V{3n}}},
         L.F{L.V{3n}, L.P{L.V{8n}, L.V{9n}}}], L.V{0n}, L.P{L.P{L.P{L.V{4n}, L.V{5n}}, L.P{L.P{L.V{6n}, L.V{7n}}, L.V{8n}}}, L.V{9n}}, (exp.need.labs(a, True{}, n, ne), (exp.need.labs(e, ok, u, p), (hp, (ins.code.labs(d, n, r), {==})))))
    case Nt.Ins.flat_grow{+e, +d}:
      +cd = Cd.Ins.code(d, 1n+n, r)
      +gr = Cd.Grow.put(2, Cd.Exp.ref(e, False{}, n), n, 1n+n, cd)
      +egr : {Out.labs(gr) == Nat.add(add.labs2(e), Out.labs(cd)) : Nat} =
        %exp.ref.labs(e, False{}, n) :
          {Out.labs(gr) == Nat.add(Nat.add(_, _), Out.labs(cd)) : Nat}
        grow.put.labs(2, Cd.Exp.ref(e, False{}, n), n, 1n+n, cd)
      +hgr : K.Yes(Nat.is_le(Out.labs(gr), Nat.add(add.labs2(e), Out.labs(cd)))) =
        %Equal.sym(Nat, Out.labs(gr), Nat.add(add.labs2(e), Out.labs(cd)), egr) :
          K.Yes(Nat.is_le(_, Nat.add(add.labs2(e), Out.labs(cd))))
        K.le.refl(Nat.add(add.labs2(e), Out.labs(cd)))
      L.le([Out.labs(Te2.need.of2(e, n, gr)), Out.labs(gr), Out.labs(cd), Exp.labs(e), Exp.ref.labs(e), Ins.labs(d), Out.labs(r)], [L.f.V5(),
         L.F{L.V{1n}, L.P{L.P{L.V{4n}, L.V{4n}}, L.V{2n}}},
         L.F{L.V{2n}, L.P{L.V{5n}, L.V{6n}}}], L.V{0n}, L.P{L.P{L.V{3n}, p.P()}, L.V{6n}}, (exp.need.labs(e, False{}, n, gr), (hgr, (ins.code.labs(d, 1n+n, r), {==}))))
    case Nt.Ins.jump{+f, +es}:
      jump.put.labs(es, Cd.Word32.fn{f}, 0n, n, r)
    case Nt.Ins.goto{+e, +es}:
      L.le([Out.labs(Cd.Goto.put(es, e, Te2.k.of2(es), 0n, n, r)), Exp.arg.labs(e), Exps.labs(es), Out.labs(r)], [L.F{L.V{0n}, L.p.V3()}], L.V{0n}, L.p.P15(), (goto.put.labs(es, e, Te2.k.of2(es), 0n, n, r), {==}))
    case Nt.Ins.ret{+e}:
      -t5 = Nat.add(Nat.add(Exp.ref.labs(e), 0n), Out.labs(r))
      +p = Te2.Put.return(e, n, r)
      +ep : {Out.labs(p) == t5 : Nat} =
        %exp.ref.labs(e, True{}, n) :
          {Out.labs(p) == Nat.add(Nat.add(_, 0n), Out.labs(r)) : Nat}
        put.labs(Ma.Op.return{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0n, r)
      +hp : K.Yes(Nat.is_le(Out.labs(p), add.labs3(e, r))) =
        %Equal.sym(Nat, Out.labs(p), t5, ep) :
          K.Yes(Nat.is_le(_, add.labs3(e, r)))
        L.le([Exp.ref.labs(e), Out.labs(r)], Nil{}, L.p.P14(), L.P{L.V{0n}, L.V{1n}}, {==})
      L.le([Out.labs(Cd.Exp.need(e, True{}, n, p)), Out.labs(p), Exp.labs(e), Exp.ref.labs(e), Out.labs(r)], [L.f.V4(),
         L.F{L.V{1n}, L.P{L.V{3n}, L.V{4n}}}], L.V{0n}, L.P{L.P{L.V{2n}, L.V{3n}}, L.V{4n}}, (exp.need.labs(e, True{}, n, p), (hp, {==})))
    case Nt.Ins.trap{}:
      %Equal.sym(Nat, Out.labs(Cd.Host.put(6, Cd.Ref.any{}, Cd.Ref.any{}, r)), Out.labs(r),
        host.put.labs(6, Cd.Ref.any{}, Cd.Ref.any{}, r)) :
        K.Yes(Nat.is_le(_, Out.labs(r)))
      K.le.refl(Out.labs(r))

def funs.labs.le(fs: List<&2, Nt.Fun>) ->
  K.Yes(Nat.is_le(Bodies.labs(Ls.Funs.bodies(fs, Nil{})), Funs.labs(fs))):
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      +t1 = Ls.Funs.bodies(rest, Nil{})
      %Equal.sym(Nat, Bodies.labs(Con{Cd.Fun.body(f), t1}),
        Nat.add(Body.labs(Cd.Fun.body(f)), Bodies.labs(t1)),
        bodies.labs.con(Cd.Fun.body(f), t1)) :
        K.Yes(Nat.is_le(_, Nat.add(Fun.labs(f), Funs.labs(rest))))
      L.le([Body.labs(Cd.Fun.body(f)), Bodies.labs(t1), Fun.labs(f), Funs.labs(rest)], [L.F{L.V{0n}, L.V{2n}}, L.F{L.V{1n}, L.V{3n}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.V{3n}}, ({\{Nt.Fun: +g => +n => +c => (+o = Te.code.Out(c, n); %Equal.sym(Nat, Body.labs(Cd.Out.body(o, g, n)), Out.labs(o), out.body.labs(o, g, n)) : K.Yes(Nat.is_le(_, Ins.labs(c))); %K.add.zero(Ins.labs(c)) : K.Yes(Nat.is_le(Out.labs(o), _)); ins.code.labs(c, n, Cd.Out{0, n, Nil{}})); \{}} : @f2: Nt.Fun -> K.Yes(Nat.is_le(Body.labs(Cd.Fun.body(f2)), Fun.labs(f2)))}(f), (funs.labs.le(rest), {==})))

def rt.labs.le(+y: Rt.Layout) ->
  K.Yes(Nat.is_le(Bodies.labs(Te2.bodies.of(y)), 2000n)):
  K.le.trans(Bodies.labs(Te2.bodies.of(y)), Funs.labs(Rt.Runtime.funs.of(y)), 2000n,
    funs.labs.le(Rt.Runtime.funs.of(y)), {==})
