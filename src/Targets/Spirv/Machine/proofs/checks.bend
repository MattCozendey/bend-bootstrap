import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/dispatch.bend as Ds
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
import ../../../../Shared/proofs/nums.bend as Nu

# What the proof of a lane asks of the machine, by computation
# ============================================================

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# words: how many the module has
def Tree(words: Nat) -> Sx.Module:
  Tt.Shader.module(words, Ma.Machine.shader())

def Code() -> Ln.Code:
  Ds.Code.of(Tree(0n))

def Ids() -> Sh.Ids:
  Tt.Shader.ids(Ma.Machine.shader())

# the number of the first variable in a function
def First() -> U32:
  1073741824

# the label of the first block; the ids below are for constants, buffers and variables
def Label() -> U32:
  Sh.Ids.var(Ids(), Ma.Vars.count())

# the lane with the number a, where the shader sees the number lane, and the buffers t at the end
def Fix(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> F.Fix:
  F.Fix{Code(), a, 0n, Mm.Clock.new(), Ids(), Label(), S.Made.ss(Nu.n28(), First()), S.Made.nx(Nu.n28(), First()), lane, more, t}

def A(s: Sh.Shader) -> Sh.Code:
  match s:
    case Sh.Shader{_, a, _, _, _}:
      a

def T(s: Sh.Shader) -> Sh.Exp:
  match s:
    case Sh.Shader{_, _, t, _, _}:
      t

def B(s: Sh.Shader) -> Sh.Code:
  match s:
    case Sh.Shader{_, _, _, b, _}:
      b

def Z(s: Sh.Shader) -> Sh.Code:
  match s:
    case Sh.Shader{_, _, _, _, c}:
      c

# Shader validation
# -----------------

def and.eq(+a1: Bool, +a2: Bool, +b1: Bool, +b2: Bool, ha: {a1 == a2 : Bool}, hb: {b1 == b2 : Bool}) -> {Bool.and(a1, b1) == Bool.and(a2, b2) : Bool}:
  Equal.trans(Bool, Bool.and(a1, b1), Bool.and(a2, b1), Bool.and(a2, b2),
    Equal.cong(Bool, Bool, x => Bool.and(x, b1), a1, a2, ha),
    Equal.cong(Bool, Bool, y => Bool.and(a2, y), b1, b2, hb))

def Fix0(ids: Sh.Ids, n0: U32, ss: List<&2, U32>) -> F.Fix:
  F.Fix{Ln.Code{False{}, Tr.Tree.none{}, Tr.Tree.none{}, Tr.Tree.none{}}, 0, 0n, Mm.Clock.new(), ids, n0, ss, 0, 0, Nil{}, Mm.Buffers{Tr.Tree.none{}}}

def Clean(+f: F.Fix) -> F.Fix:
  Fix0(F.Fix.ids(f), F.Fix.n0(f), F.Fix.ss(f))

def bin.ok.clean(t: Bool, +f: F.Fix, +n: U32, +ks: List<&2, U32>) -> {X.Bin.ok(t, f, n, ks) == X.Bin.ok(t, Clean(f), n, ks) : Bool}:
  match t:
    case True{}:
      {==}
    case False{}:
      {==}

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
      and.eq(X.Exp.ok(x, f, n, ks), X.Exp.ok(x, Clean(f), n, ks),
        X.Exp.ok(y, f, j, Con{a, ks}) && X.Bin.ok(t, f, Tt.Exp.next(y, j), ks2),
        X.Exp.ok(y, Clean(f), j, Con{a, ks}) && X.Bin.ok(t, Clean(f), Tt.Exp.next(y, j), ks2),
        exp.ok.clean(x, f, n, ks),
        and.eq(X.Exp.ok(y, f, j, Con{a, ks}), X.Exp.ok(y, Clean(f), j, Con{a, ks}),
          X.Bin.ok(t, f, Tt.Exp.next(y, j), ks2), X.Bin.ok(t, Clean(f), Tt.Exp.next(y, j), ks2),
          exp.ok.clean(y, f, j, Con{a, ks}), bin.ok.clean(t, f, Tt.Exp.next(y, j), ks2)))
    case Sh.Exp.ones{+x}:
      Equal.cong(Bool, Bool, v => v && F.New(Tt.Exp.next(x, n), F.Fix.n0(f), Con{Tt.Exp.id(x, F.Fix.ids(f), n), ks}),
        X.Exp.ok(x, f, n, ks), X.Exp.ok(x, Clean(f), n, ks), exp.ok.clean(x, f, n, ks))
    case Sh.Exp.pick{+c, +x, +y}:
      +t = Tt.Exp.next(c, n)
      +j = Tt.Exp.next(x, U32.inc(t))
      +a = Tt.Exp.id(x, F.Fix.ids(f), U32.inc(t))
      +tail1 = F.New(Tt.Exp.next(y, j), F.Fix.n0(f), Con{Tt.Exp.id(y, F.Fix.ids(f), j), Con{a, Con{t, ks}}})
      and.eq(X.Exp.ok(c, f, n, ks), X.Exp.ok(c, Clean(f), n, ks),
        F.New(t, F.Fix.n0(f), Con{Tt.Exp.id(c, F.Fix.ids(f), n), ks}) && (E.Const.ok(f, 0) && (X.Exp.ok(x, f, U32.inc(t), Con{t, ks}) && (X.Exp.ok(y, f, j, Con{a, Con{t, ks}}) && tail1))),
        F.New(t, F.Fix.n0(f), Con{Tt.Exp.id(c, F.Fix.ids(f), n), ks}) && (E.Const.ok(f, 0) && (X.Exp.ok(x, Clean(f), U32.inc(t), Con{t, ks}) && (X.Exp.ok(y, Clean(f), j, Con{a, Con{t, ks}}) && tail1))),
        exp.ok.clean(c, f, n, ks),
        Equal.cong(Bool, Bool, v => F.New(t, F.Fix.n0(f), Con{Tt.Exp.id(c, F.Fix.ids(f), n), ks}) && (E.Const.ok(f, 0) && v),
          X.Exp.ok(x, f, U32.inc(t), Con{t, ks}) && (X.Exp.ok(y, f, j, Con{a, Con{t, ks}}) && tail1),
          X.Exp.ok(x, Clean(f), U32.inc(t), Con{t, ks}) && (X.Exp.ok(y, Clean(f), j, Con{a, Con{t, ks}}) && tail1),
          and.eq(X.Exp.ok(x, f, U32.inc(t), Con{t, ks}), X.Exp.ok(x, Clean(f), U32.inc(t), Con{t, ks}),
            X.Exp.ok(y, f, j, Con{a, Con{t, ks}}) && tail1, X.Exp.ok(y, Clean(f), j, Con{a, Con{t, ks}}) && tail1,
            exp.ok.clean(x, f, U32.inc(t), Con{t, ks}),
            Equal.cong(Bool, Bool, v => v && tail1, X.Exp.ok(y, f, j, Con{a, Con{t, ks}}), X.Exp.ok(y, Clean(f), j, Con{a, Con{t, ks}}), exp.ok.clean(y, f, j, Con{a, Con{t, ks}})))))
    case Sh.Exp.lane{}:
      {==}

def code.ok.clean(c: Sh.Code, is_cases: Bool, +f: F.Fix, +n: U32) -> {C.Code.ok(c, is_cases, f, n) == C.Code.ok(c, is_cases, Clean(f), n) : Bool}:
  match c is_cases:
    case Sh.Code.end{} _:
      {==}
    case Sh.Code.set{+v, +e, +d} False{}:
      +n2 = Tt.Exp.next(e, n)
      and.eq(X.Exp.ok(e, f, n, Nil{}), X.Exp.ok(e, Clean(f), n, Nil{}),
        Sl.Var.ok(F.Fix.ss(f), 0, v) && C.Code.ok(d, False{}, f, n2),
        Sl.Var.ok(F.Fix.ss(f), 0, v) && C.Code.ok(d, False{}, Clean(f), n2),
        exp.ok.clean(e, f, n, Nil{}),
        Equal.cong(Bool, Bool, x => Sl.Var.ok(F.Fix.ss(f), 0, v) && x, C.Code.ok(d, False{}, f, n2), C.Code.ok(d, False{}, Clean(f), n2), code.ok.clean(d, False{}, f, n2)))
    case Sh.Code.put{+b, +i, +e, +d} False{}:
      +j = Tt.Exp.next(i, n)
      +p = Tt.Exp.next(e, j)
      +a = Tt.Exp.id(i, F.Fix.ids(f), n)
      +mid = F.New(p, F.Fix.n0(f), [Tt.Exp.id(e, F.Fix.ids(f), j), a])
      and.eq(X.Exp.ok(i, f, n, Nil{}), X.Exp.ok(i, Clean(f), n, Nil{}),
        X.Exp.ok(e, f, j, [a]) && (mid && (E.Buf.ok(4n, 0, b) && (E.Const.ok(f, 0) && C.Code.ok(d, False{}, f, U32.inc(p))))),
        X.Exp.ok(e, Clean(f), j, [a]) && (mid && (E.Buf.ok(4n, 0, b) && (E.Const.ok(f, 0) && C.Code.ok(d, False{}, Clean(f), U32.inc(p))))),
        exp.ok.clean(i, f, n, Nil{}),
        and.eq(X.Exp.ok(e, f, j, [a]), X.Exp.ok(e, Clean(f), j, [a]),
          mid && (E.Buf.ok(4n, 0, b) && (E.Const.ok(f, 0) && C.Code.ok(d, False{}, f, U32.inc(p)))),
          mid && (E.Buf.ok(4n, 0, b) && (E.Const.ok(f, 0) && C.Code.ok(d, False{}, Clean(f), U32.inc(p)))),
          exp.ok.clean(e, f, j, [a]),
          Equal.cong(Bool, Bool, x => mid && (E.Buf.ok(4n, 0, b) && (E.Const.ok(f, 0) && x)),
            C.Code.ok(d, False{}, f, U32.inc(p)), C.Code.ok(d, False{}, Clean(f), U32.inc(p)), code.ok.clean(d, False{}, f, U32.inc(p)))))
    case Sh.Code.if{+e, +a, +b, +d} False{}:
      +l = Tt.Exp.next(e, n)
      +na = U32.add(l, 4)
      +nb = Tt.Code.next(a, na)
      +nd = Tt.Code.next(b, nb)
      +mid = F.New(U32.add(l, 3), F.Fix.n0(f), [Tt.Exp.id(e, F.Fix.ids(f), n)])
      and.eq(X.Exp.ok(e, f, n, Nil{}), X.Exp.ok(e, Clean(f), n, Nil{}),
        mid && (E.Const.ok(f, 0) && (C.Code.ok(a, False{}, f, na) && (C.Code.ok(b, False{}, f, nb) && C.Code.ok(d, False{}, f, nd)))),
        mid && (E.Const.ok(f, 0) && (C.Code.ok(a, False{}, Clean(f), na) && (C.Code.ok(b, False{}, Clean(f), nb) && C.Code.ok(d, False{}, Clean(f), nd)))),
        exp.ok.clean(e, f, n, Nil{}),
        Equal.cong(Bool, Bool, x => mid && (E.Const.ok(f, 0) && x),
          C.Code.ok(a, False{}, f, na) && (C.Code.ok(b, False{}, f, nb) && C.Code.ok(d, False{}, f, nd)),
          C.Code.ok(a, False{}, Clean(f), na) && (C.Code.ok(b, False{}, Clean(f), nb) && C.Code.ok(d, False{}, Clean(f), nd)),
          and.eq(C.Code.ok(a, False{}, f, na), C.Code.ok(a, False{}, Clean(f), na),
            C.Code.ok(b, False{}, f, nb) && C.Code.ok(d, False{}, f, nd),
            C.Code.ok(b, False{}, Clean(f), nb) && C.Code.ok(d, False{}, Clean(f), nd),
            code.ok.clean(a, False{}, f, na),
            and.eq(C.Code.ok(b, False{}, f, nb), C.Code.ok(b, False{}, Clean(f), nb),
              C.Code.ok(d, False{}, f, nd), C.Code.ok(d, False{}, Clean(f), nd),
              code.ok.clean(b, False{}, f, nb), code.ok.clean(d, False{}, f, nd)))))
    case Sh.Code.switch{+e, +cs, +d} False{}:
      +na = Tt.Cases.count(cs, U32.inc(Tt.Exp.next(e, n)))
      +nd = Tt.Code.next(cs, na)
      and.eq(X.Exp.ok(e, f, n, Nil{}), X.Exp.ok(e, Clean(f), n, Nil{}),
        C.Code.ok(cs, True{}, f, na) && C.Code.ok(d, False{}, f, nd),
        C.Code.ok(cs, True{}, Clean(f), na) && C.Code.ok(d, False{}, Clean(f), nd),
        exp.ok.clean(e, f, n, Nil{}),
        and.eq(C.Code.ok(cs, True{}, f, na), C.Code.ok(cs, True{}, Clean(f), na),
          C.Code.ok(d, False{}, f, nd), C.Code.ok(d, False{}, Clean(f), nd),
          code.ok.clean(cs, True{}, f, na), code.ok.clean(d, False{}, f, nd)))
    case Sh.Code.case{+a, +cs} True{}:
      +nc = Tt.Code.next(a, n)
      and.eq(C.Code.ok(a, False{}, f, n), C.Code.ok(a, False{}, Clean(f), n),
        C.Code.ok(cs, True{}, f, nc), C.Code.ok(cs, True{}, Clean(f), nc),
        code.ok.clean(a, False{}, f, n), code.ok.clean(cs, True{}, f, nc))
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

def loop.ok.clean(+t: Sh.Exp, +b: Sh.Code, +f: F.Fix, +h: U32) -> {Lo.Loop.ok(t, b, f, h) == Lo.Loop.ok(t, b, Clean(f), h) : Bool}:
  +n = U32.add(h, 4)
  +y = Tt.Exp.next(t, n)
  +mid = F.New(y, F.Fix.n0(f), [Tt.Exp.id(t, F.Fix.ids(f), n)])
  and.eq(X.Exp.ok(t, f, n, Nil{}), X.Exp.ok(t, Clean(f), n, Nil{}),
    mid && (E.Const.ok(f, 0) && C.Code.ok(b, False{}, f, U32.inc(y))),
    mid && (E.Const.ok(f, 0) && C.Code.ok(b, False{}, Clean(f), U32.inc(y))),
    exp.ok.clean(t, f, n, Nil{}),
    Equal.cong(Bool, Bool, x => mid && (E.Const.ok(f, 0) && x),
      C.Code.ok(b, False{}, f, U32.inc(y)), C.Code.ok(b, False{}, Clean(f), U32.inc(y)), code.ok.clean(b, False{}, f, U32.inc(y))))

def shader.ok.clean(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +f: F.Fix, +l: U32) -> {S.Shader.ok(a, t, b, c, f, l) == S.Shader.ok(a, t, b, c, Clean(f), l) : Bool}:
  +na = U32.inc(l)
  +h = Tt.Code.next(a, na)
  +nb = U32.inc(Tt.Exp.next(t, U32.add(h, 4)))
  +nc = Tt.Code.next(b, nb)
  Equal.cong(Bool, Bool, x => C.Vars.ok(f) && x,
    C.Code.ok(a, False{}, f, na) && (Lo.Loop.ok(t, b, f, h) && C.Code.ok(c, False{}, f, nc)),
    C.Code.ok(a, False{}, Clean(f), na) && (Lo.Loop.ok(t, b, Clean(f), h) && C.Code.ok(c, False{}, Clean(f), nc)),
    and.eq(C.Code.ok(a, False{}, f, na), C.Code.ok(a, False{}, Clean(f), na),
      Lo.Loop.ok(t, b, f, h) && C.Code.ok(c, False{}, f, nc),
      Lo.Loop.ok(t, b, Clean(f), h) && C.Code.ok(c, False{}, Clean(f), nc),
      code.ok.clean(a, False{}, f, na),
      and.eq(Lo.Loop.ok(t, b, f, h), Lo.Loop.ok(t, b, Clean(f), h),
        C.Code.ok(c, False{}, f, nc), C.Code.ok(c, False{}, Clean(f), nc),
        loop.ok.clean(t, b, f, h), code.ok.clean(c, False{}, f, nc))))

def F0() -> F.Fix:
  Fix0(Ks.Ids0(), 120, S.Made.ss(Nu.n28(), First()))

def ids.unfold(-u: Unit) -> {Ids() == Tt.Shader.ids(Ma.Machine.shader()) : Sh.Ids}:
  {==}

def ids.is() -> {Ids() == Ks.Ids0() : Sh.Ids}:
  Equal.trans(Sh.Ids, Ids(), Tt.Shader.ids(Ma.Machine.shader()), Ks.Ids0(), ids.unfold(Unit{}), Ks.shader.ids())

def label.unfold(-u: Unit) -> {Label() == Sh.Ids.var(Ids(), Ma.Vars.count()) : U32}:
  {==}

def label.is() -> {Label() == 120 : U32}:
  Equal.trans(U32, Label(), Sh.Ids.var(Ids(), Ma.Vars.count()), 120, label.unfold(Unit{}),
    Equal.trans(U32, Sh.Ids.var(Ids(), Ma.Vars.count()), Sh.Ids.var(Ks.Ids0(), Ma.Vars.count()), 120,
      Equal.cong(Sh.Ids, U32, x => Sh.Ids.var(x, Ma.Vars.count()), Ids(), Ks.Ids0(), ids.is()), {==}))

def clean.fix.open(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> {Clean(Fix(a, lane, more, t)) == Fix0(Ids(), Label(), S.Made.ss(Nu.n28(), First())) : F.Fix}:
  {==}

def clean.fix(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> {Clean(Fix(a, lane, more, t)) == F0() : F.Fix}:
  Equal.trans(F.Fix, Clean(Fix(a, lane, more, t)), Fix0(Ids(), Label(), S.Made.ss(Nu.n28(), First())), F0(),
    clean.fix.open(a, lane, more, t),
    Equal.trans(F.Fix, Fix0(Ids(), Label(), S.Made.ss(Nu.n28(), First())), Fix0(Ks.Ids0(), Label(), S.Made.ss(Nu.n28(), First())), F0(),
      Equal.cong(Sh.Ids, F.Fix, ids => Fix0(ids, Label(), S.Made.ss(Nu.n28(), First())), Ids(), Ks.Ids0(), ids.is()),
      Equal.cong(U32, F.Fix, n0 => Fix0(Ks.Ids0(), n0, S.Made.ss(Nu.n28(), First())), Label(), 120, label.is())))

# Check the complete shader with the computed IDs and the fixed variable
# slots. Clean removes lane inputs before the closed computation.
def ok.closed() -> Yes(S.Shader.ok(A(Ma.Machine.shader()), T(Ma.Machine.shader()), B(Ma.Machine.shader()), Z(Ma.Machine.shader()), F0(), 120)):
  {==}

def ok.of(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +f: F.Fix, +f0: F.Fix, +l: U32, +l0: U32, e: {Clean(f) == f0 : F.Fix}, el: {l == l0 : U32}, h: Yes(S.Shader.ok(a, t, b, c, f0, l0))) -> Yes(S.Shader.ok(a, t, b, c, f, l)):
  Equal.trans(Bool, S.Shader.ok(a, t, b, c, f, l), S.Shader.ok(a, t, b, c, Clean(f), l), True{},
    shader.ok.clean(a, t, b, c, f, l),
    Equal.trans(Bool, S.Shader.ok(a, t, b, c, Clean(f), l), S.Shader.ok(a, t, b, c, f0, l), True{},
      Equal.cong(F.Fix, Bool, x => S.Shader.ok(a, t, b, c, x, l), Clean(f), f0, e),
      Equal.trans(Bool, S.Shader.ok(a, t, b, c, f0, l), S.Shader.ok(a, t, b, c, f0, l0), True{},
        Equal.cong(U32, Bool, x => S.Shader.ok(a, t, b, c, f0, x), l, l0, el), h)))

# the lane is a variable here: no check looks at it
def ok(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) ->
  Yes(S.Shader.ok(A(Ma.Machine.shader()), T(Ma.Machine.shader()), B(Ma.Machine.shader()), Z(Ma.Machine.shader()), Fix(a, lane, more, t), Label())):
  ok.of(A(Ma.Machine.shader()), T(Ma.Machine.shader()), B(Ma.Machine.shader()), Z(Ma.Machine.shader()), Fix(a, lane, more, t), F0(), Label(), 120,
    clean.fix(a, lane, more, t), label.is(), ok.closed())

# the labels are new
def fresh() -> Yes(La.Fresh(Tt.Shader.blocks(Ma.Machine.shader(), Ids(), Label()), Tr.Tree.none{})):
  %Equal.sym(Sh.Ids, Ids(), Ks.Ids0(), ids.is()) :
    Yes(La.Fresh(Tt.Shader.blocks(Ma.Machine.shader(), _, Label()), Tr.Tree.none{}))
  %Equal.sym(U32, Label(), 120, label.is()) :
    Yes(La.Fresh(Tt.Shader.blocks(Ma.Machine.shader(), Ks.Ids0(), _), Tr.Tree.none{}))
  {==}
