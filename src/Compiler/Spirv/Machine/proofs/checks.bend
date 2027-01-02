import Base
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../../Spirv/shared/lane.bend as Ln
import ../../../../Spirv/shared/dispatch.bend as Ds
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/tree.bend as Tt
import ../../Shader/proofs/facts.bend as F
import ../../Shader/proofs/env.bend as E
import ../../Shader/proofs/slots.bend as Sl
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/loop.bend as Lo
import ../../Shader/proofs/labels.bend as La
import ../../Shader/proofs/shader.bend as S
import ../impl.bend as Ma
import ./ks.bend as Ks
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/kit.bend as K
import ../../Shader/proofs/meaning.bend as Me

# What the proof of a lane asks of the machine, by computation
# ============================================================


# words: how many the module has
def Tree(words: Nat) -> Sx.Module:
  Tt.Shader.module(words, Ma.Machine.shader())

def Code() -> Ln.Code:
  Ds.Code.of(Tree(0n))

def Ids() -> Sh.Ids:
  Tt.ids.shader()

# the number of the first variable in a function
def First() -> U32:
  1073741824

# the label of the first block; the ids below are for constants, buffers and variables
def Label() -> U32:
  Sh.Ids.var(Ids(), Ma.Vars.count())

def Fix.Code(a: U32, lane: U32, more: List<&2, Sx.Val>, t: Mm.Buffers) -> F.Fix:
  F.Fix{Code(), a, 0n, Mm.Clock.new(), Ids(), Label(), S.Made.ss(28n, First()), S.Made.nx(28n, First()), lane, more, t}


# the lane with the number a, where the shader sees the number lane, and the buffers t at the end
def Fix(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> F.Fix:
  Fix.Code(a, lane, more, t)

def A(s: Sh.Shader) -> Sh.Code:
  match s:
    case Sh.Shader{_, a, _, _, _}:
      a

def first.A() -> Tt.Tail:
  S.Shader.first(A(Ma.Machine.shader()), Ids(), Label())

def start.count() -> Tt.Tail:
  Tt.Tail.start(Ma.Vars.count(), Ids(), first.A())


def T(s: Sh.Shader) -> Sh.Exp:
  match s:
    case Sh.Shader{_, _, t, _, _}:
      t

def B(s: Sh.Shader) -> Sh.Code:
  match s:
    case Sh.Shader{_, _, _, b, _}:
      b

def run.T(j: Nat, vs2: List<&2, U32>, bs: Mm.Buffers) -> Maybe<&2, Me.St>:
  Lo.Loop.run(j, T(Ma.Machine.shader()), B(Ma.Machine.shader()), 0, vs2, bs)


def Z(s: Sh.Shader) -> Sh.Code:
  match s:
    case Sh.Shader{_, _, _, _, c}:
      c

# Shader.ok in pieces
# -------------------

def Fix0(ids: Sh.Ids, n0: U32, ss: List<&2, U32>) -> F.Fix:
  F.Fix{Ln.Code{False{}, Tr.Tree.none{}, Tr.Tree.none{}, Tr.Tree.none{}}, 0, 0n, Mm.Clock.new(), ids, n0, ss, 0, 0, Nil{}, Mm.Buffers{Tr.Tree.none{}}}

def Clean(+f: F.Fix) -> F.Fix:
  Fix0(F.Fix.ids(f), F.Fix.n0(f), F.Fix.ss(f))

def exp.ok.clean(e: Sh.Exp, +f: F.Fix, +n: U32, +ks: List<&2, U32>) -> {X.Exp.ok(e, f, n, ks) == X.Exp.ok(e, Clean(f), n, ks) : Bool}:
  match e:
    case Sh.Exp.k{_}:
      {==}
    case Sh.Exp.var{_}:
      {==}
    case Sh.Exp.at{+b, +i}:
      +j = Tt.Exp.next(i, n)
      +a = Tt.Exp.id(i, F.Fix.ids(f), n)
      Equal.cong(Bool, Bool, x => x && (F.New(j, F.Fix.n0(f), Con{a, ks}) && (F.New(U32.inc(j), F.Fix.n0(f), Con{j, Con{a, ks}}) && (E.Buf.ok(4n, 0, b) && E.Const.ok(f, 0)))),
        X.Exp.ok(i, f, n, ks), X.Exp.ok(i, Clean(f), n, ks), exp.ok.clean(i, f, n, ks))
    case Sh.Exp.op{+o, +x, +y}:
      +j = Tt.Exp.next(x, n)
      +a = Tt.Exp.id(x, F.Fix.ids(f), n)
      +t = Sh.Bin.is_test(o)
      +ks2 : List<&2, U32> = Con{Tt.Exp.id(y, F.Fix.ids(f), j), Con{a, ks}}
      Bo.and.both(X.Exp.ok(x, f, n, ks), X.Exp.ok(y, f, j, Con{a, ks}) && X.Bin.ok(t, f, Tt.Exp.next(y, j), ks2), X.Exp.ok(x, Clean(f), n, ks), X.Exp.ok(y, Clean(f), j, Con{a, ks}) && X.Bin.ok(t, Clean(f), Tt.Exp.next(y, j), ks2), exp.ok.clean(x, f, n, ks), Bo.and.both(X.Exp.ok(y, f, j, Con{a, ks}), X.Bin.ok(t, f, Tt.Exp.next(y, j), ks2), X.Exp.ok(y, Clean(f), j, Con{a, ks}), X.Bin.ok(t, Clean(f), Tt.Exp.next(y, j), ks2), exp.ok.clean(y, f, j, Con{a, ks}), By.bool(t, t2 => {X.Bin.ok(t2, f, Tt.Exp.next(y, j), ks2) == X.Bin.ok(t2, Clean(f), Tt.Exp.next(y, j), ks2) : Bool}, {==}, {==})))
    case Sh.Exp.ones{+x}:
      Equal.cong(Bool, Bool, v => v && F.New(Tt.Exp.next(x, n), F.Fix.n0(f), Con{Tt.Exp.id(x, F.Fix.ids(f), n), ks}),
        X.Exp.ok(x, f, n, ks), X.Exp.ok(x, Clean(f), n, ks), exp.ok.clean(x, f, n, ks))
    case Sh.Exp.pick{+c, +x, +y}:
      +t = Tt.Exp.next(c, n)
      +j = Tt.Exp.next(x, U32.inc(t))
      +a = Tt.Exp.id(x, F.Fix.ids(f), U32.inc(t))
      +tail1 = F.New(Tt.Exp.next(y, j), F.Fix.n0(f), Con{Tt.Exp.id(y, F.Fix.ids(f), j), Con{a, Con{t, ks}}})
      Bo.and.both(X.Exp.ok(c, f, n, ks), F.New(t, F.Fix.n0(f), Con{Tt.Exp.id(c, F.Fix.ids(f), n), ks}) && (E.Const.ok(f, 0) && (X.Exp.ok(x, f, U32.inc(t), Con{t, ks}) && (X.Exp.ok(y, f, j, Con{a, Con{t, ks}}) && tail1))), X.Exp.ok(c, Clean(f), n, ks), F.New(t, F.Fix.n0(f), Con{Tt.Exp.id(c, F.Fix.ids(f), n), ks}) && (E.Const.ok(f, 0) && (X.Exp.ok(x, Clean(f), U32.inc(t), Con{t, ks}) && (X.Exp.ok(y, Clean(f), j, Con{a, Con{t, ks}}) && tail1))), exp.ok.clean(c, f, n, ks), Equal.cong(Bool, Bool, v => F.New(t, F.Fix.n0(f), Con{Tt.Exp.id(c, F.Fix.ids(f), n), ks}) && (E.Const.ok(f, 0) && v),
          X.Exp.ok(x, f, U32.inc(t), Con{t, ks}) && (X.Exp.ok(y, f, j, Con{a, Con{t, ks}}) && tail1),
          X.Exp.ok(x, Clean(f), U32.inc(t), Con{t, ks}) && (X.Exp.ok(y, Clean(f), j, Con{a, Con{t, ks}}) && tail1),
          Bo.and.both(X.Exp.ok(x, f, U32.inc(t), Con{t, ks}), X.Exp.ok(y, f, j, Con{a, Con{t, ks}}) && tail1, X.Exp.ok(x, Clean(f), U32.inc(t), Con{t, ks}), X.Exp.ok(y, Clean(f), j, Con{a, Con{t, ks}}) && tail1, exp.ok.clean(x, f, U32.inc(t), Con{t, ks}), Equal.cong(Bool, Bool, v => v && tail1, X.Exp.ok(y, f, j, Con{a, Con{t, ks}}), X.Exp.ok(y, Clean(f), j, Con{a, Con{t, ks}}), exp.ok.clean(y, f, j, Con{a, Con{t, ks}})))))
    case Sh.Exp.lane{}:
      {==}

def code.ok.clean(c: Sh.Code, is_cases: Bool, +f: F.Fix, +n: U32) -> {C.Code.ok(c, is_cases, f, n) == C.Code.ok(c, is_cases, Clean(f), n) : Bool}:
  match c is_cases:
    case Sh.Code.end{} _:
      {==}
    case Sh.Code.set{+v, +e, +d} False{}:
      +n2 = Tt.Exp.next(e, n)
      Bo.and.both(X.Exp.ok(e, f, n, Nil{}), Sl.Var.ok(F.Fix.ss(f), 0, v) && C.Code.ok(d, False{}, f, n2), X.Exp.ok(e, Clean(f), n, Nil{}), Sl.Var.ok(F.Fix.ss(f), 0, v) && C.Code.ok(d, False{}, Clean(f), n2), exp.ok.clean(e, f, n, Nil{}), Equal.cong(Bool, Bool, x => Sl.Var.ok(F.Fix.ss(f), 0, v) && x, C.Code.ok(d, False{}, f, n2), C.Code.ok(d, False{}, Clean(f), n2), code.ok.clean(d, False{}, f, n2)))
    case Sh.Code.put{+b, +i, +e, +d} False{}:
      +j = Tt.Exp.next(i, n)
      +p = Tt.Exp.next(e, j)
      +a = Tt.Exp.id(i, F.Fix.ids(f), n)
      +mid = F.New(p, F.Fix.n0(f), [Tt.Exp.id(e, F.Fix.ids(f), j), a])
      Bo.and.both(X.Exp.ok(i, f, n, Nil{}), X.Exp.ok(e, f, j, [a]) && (mid && (E.Buf.ok(4n, 0, b) && (E.Const.ok(f, 0) && C.Code.ok(d, False{}, f, U32.inc(p))))), X.Exp.ok(i, Clean(f), n, Nil{}), X.Exp.ok(e, Clean(f), j, [a]) && (mid && (E.Buf.ok(4n, 0, b) && (E.Const.ok(f, 0) && C.Code.ok(d, False{}, Clean(f), U32.inc(p))))), exp.ok.clean(i, f, n, Nil{}), Bo.and.both(X.Exp.ok(e, f, j, [a]), mid && (E.Buf.ok(4n, 0, b) && (E.Const.ok(f, 0) && C.Code.ok(d, False{}, f, U32.inc(p)))), X.Exp.ok(e, Clean(f), j, [a]), mid && (E.Buf.ok(4n, 0, b) && (E.Const.ok(f, 0) && C.Code.ok(d, False{}, Clean(f), U32.inc(p)))), exp.ok.clean(e, f, j, [a]), Equal.cong(Bool, Bool, x => mid && (E.Buf.ok(4n, 0, b) && (E.Const.ok(f, 0) && x)),
            C.Code.ok(d, False{}, f, U32.inc(p)), C.Code.ok(d, False{}, Clean(f), U32.inc(p)), code.ok.clean(d, False{}, f, U32.inc(p)))))
    case Sh.Code.if{+e, +a, +b, +d} False{}:
      +l = Tt.Exp.next(e, n)
      +na = U32.add(l, 4)
      +nb = Tt.Code.next(a, na)
      +nd = Tt.Code.next(b, nb)
      +mid = F.New(U32.add(l, 3), F.Fix.n0(f), [Tt.Exp.id(e, F.Fix.ids(f), n)])
      Bo.and.both(X.Exp.ok(e, f, n, Nil{}), mid && (E.Const.ok(f, 0) && (C.Code.ok(a, False{}, f, na) && (C.Code.ok(b, False{}, f, nb) && C.Code.ok(d, False{}, f, nd)))), X.Exp.ok(e, Clean(f), n, Nil{}), mid && (E.Const.ok(f, 0) && (C.Code.ok(a, False{}, Clean(f), na) && (C.Code.ok(b, False{}, Clean(f), nb) && C.Code.ok(d, False{}, Clean(f), nd)))), exp.ok.clean(e, f, n, Nil{}), Equal.cong(Bool, Bool, x => mid && (E.Const.ok(f, 0) && x),
          C.Code.ok(a, False{}, f, na) && (C.Code.ok(b, False{}, f, nb) && C.Code.ok(d, False{}, f, nd)),
          C.Code.ok(a, False{}, Clean(f), na) && (C.Code.ok(b, False{}, Clean(f), nb) && C.Code.ok(d, False{}, Clean(f), nd)),
          Bo.and.both(C.Code.ok(a, False{}, f, na), C.Code.ok(b, False{}, f, nb) && C.Code.ok(d, False{}, f, nd), C.Code.ok(a, False{}, Clean(f), na), C.Code.ok(b, False{}, Clean(f), nb) && C.Code.ok(d, False{}, Clean(f), nd), code.ok.clean(a, False{}, f, na), Bo.and.both(C.Code.ok(b, False{}, f, nb), C.Code.ok(d, False{}, f, nd), C.Code.ok(b, False{}, Clean(f), nb), C.Code.ok(d, False{}, Clean(f), nd), code.ok.clean(b, False{}, f, nb), code.ok.clean(d, False{}, f, nd)))))
    case Sh.Code.switch{+e, +cs, +d} False{}:
      +na = Tt.Cases.count(cs, U32.inc(Tt.Exp.next(e, n)))
      +nd = Tt.Code.next(cs, na)
      Bo.and.both(X.Exp.ok(e, f, n, Nil{}), C.Code.ok(cs, True{}, f, na) && C.Code.ok(d, False{}, f, nd), X.Exp.ok(e, Clean(f), n, Nil{}), C.Code.ok(cs, True{}, Clean(f), na) && C.Code.ok(d, False{}, Clean(f), nd), exp.ok.clean(e, f, n, Nil{}), Bo.and.both(C.Code.ok(cs, True{}, f, na), C.Code.ok(d, False{}, f, nd), C.Code.ok(cs, True{}, Clean(f), na), C.Code.ok(d, False{}, Clean(f), nd), code.ok.clean(cs, True{}, f, na), code.ok.clean(d, False{}, f, nd)))
    case Sh.Code.case{+a, +cs} True{}:
      +nc = Tt.Code.next(a, n)
      Bo.and.both(C.Code.ok(a, False{}, f, n), C.Code.ok(cs, True{}, f, nc), C.Code.ok(a, False{}, Clean(f), n), C.Code.ok(cs, True{}, Clean(f), nc), code.ok.clean(a, False{}, f, n), code.ok.clean(cs, True{}, f, nc))
    case Sh.Code.set{_, _, _} True{}:
      {==}
    case Sh.Code.put{_, _, _, _} True{}:
      {==}
    case Sh.Code.if{_, _, _, _} True{}:
      {==}
    case Sh.Code.switch{_, _, _} True{}:
      {==}
    case Sh.Code.case{_, _} False{}:
      {==}

def F0() -> F.Fix:
  Fix0(Ks.Ids0(), 120, S.Made.ss(28n, First()))

def ids.unfold(-u: Unit) -> {Ids() == Tt.ids.shader() : Sh.Ids}:
  {==}

def ids.is() -> {Ids() == Ks.Ids0() : Sh.Ids}:
  -t1 = Tt.Ids.of(Tt.Shader.ks(Ma.Machine.shader()))
  %{(%Equal.trans(Sh.Ids, t1, Tt.Ids.of(Ks.KS()), Ks.Ids0(), (%Ks.shader.ks() : {t1 == Tt.Ids.of(_) : Sh.Ids}; {==}), {==}) : {Tt.ids.shader() == _ : Sh.Ids}; {==}) : {Tt.ids.shader() == Ks.Ids0() : Sh.Ids}} : {Ids() == _ : Sh.Ids}
  ids.unfold(Unit{})

def label.unfold(-u: Unit) -> {Label() == Sh.Ids.var(Ids(), Ma.Vars.count()) : U32}:
  {==}

def label.is() -> {Label() == 120 : U32}:
  %Equal.trans(U32, Sh.Ids.var(Ids(), Ma.Vars.count()), Sh.Ids.var(Ks.Ids0(), Ma.Vars.count()), 120,
      Equal.cong(Sh.Ids, U32, x => Sh.Ids.var(x, Ma.Vars.count()), Ids(), Ks.Ids0(), ids.is()), {==}) : {Label() == _ : U32}
  label.unfold(Unit{})

def ok.of(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +f: F.Fix, +f0: F.Fix, +l: U32, +l0: U32, e: {Clean(f) == f0 : F.Fix}, el: {l == l0 : U32}, h: K.Yes(S.Shader.ok(a, t, b, c, f0, l0))) -> K.Yes(S.Shader.ok(a, t, b, c, f, l)):
  Equal.trans(Bool, S.Shader.ok(a, t, b, c, f, l), S.Shader.ok(a, t, b, c, Clean(f), l), True{},
    (+na = U32.inc(l); +h2 = Tt.Code.next(a, na); +nb = U32.inc(Tt.Exp.next(t, U32.add(h2, 4))); +nc = Tt.Code.next(b, nb); Equal.cong(Bool, Bool, x3 => C.Vars.ok(f) && x3, C.Code.ok(a, False{}, f, na) && (Lo.Loop.ok(t, b, f, h2) && C.Code.ok(c, False{}, f, nc)), C.Code.ok(a, False{}, Clean(f), na) && (Lo.Loop.ok(t, b, Clean(f), h2) && C.Code.ok(c, False{}, Clean(f), nc)), Bo.and.both(C.Code.ok(a, False{}, f, na), Lo.Loop.ok(t, b, f, h2) && C.Code.ok(c, False{}, f, nc), C.Code.ok(a, False{}, Clean(f), na), Lo.Loop.ok(t, b, Clean(f), h2) && C.Code.ok(c, False{}, Clean(f), nc), code.ok.clean(a, False{}, f, na), Bo.and.both(Lo.Loop.ok(t, b, f, h2), C.Code.ok(c, False{}, f, nc), Lo.Loop.ok(t, b, Clean(f), h2), C.Code.ok(c, False{}, Clean(f), nc), (+n = U32.add(h2, 4); +y = Tt.Exp.next(t, n); +mid = F.New(y, F.Fix.n0(f), [Tt.Exp.id(t, F.Fix.ids(f), n)]); Bo.and.both(X.Exp.ok(t, f, n, Nil{}), mid && (E.Const.ok(f, 0) && C.Code.ok(b, False{}, f, U32.inc(y))), X.Exp.ok(t, Clean(f), n, Nil{}), mid && (E.Const.ok(f, 0) && C.Code.ok(b, False{}, Clean(f), U32.inc(y))), exp.ok.clean(t, f, n, Nil{}), Equal.cong(Bool, Bool, x2 => mid && (E.Const.ok(f, 0) && x2), C.Code.ok(b, False{}, f, U32.inc(y)), C.Code.ok(b, False{}, Clean(f), U32.inc(y)), code.ok.clean(b, False{}, f, U32.inc(y))))), code.ok.clean(c, False{}, f, nc))))),
    Equal.trans(Bool, S.Shader.ok(a, t, b, c, Clean(f), l), S.Shader.ok(a, t, b, c, f0, l), True{},
      Equal.cong(F.Fix, Bool, x => S.Shader.ok(a, t, b, c, x, l), Clean(f), f0, e),
      Equal.trans(Bool, S.Shader.ok(a, t, b, c, f0, l), S.Shader.ok(a, t, b, c, f0, l0), True{},
        Equal.cong(U32, Bool, x => S.Shader.ok(a, t, b, c, f0, x), l, l0, el), h)))
