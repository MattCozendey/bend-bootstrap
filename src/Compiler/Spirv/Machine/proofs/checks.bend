import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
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
  F.Fix{Code(), a, 0n, Mm.Clock.new(), Ids(), Label(), S.Made.ss(28n, First()), S.Made.nx(28n, First()), lane, more, t}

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

# Shader.ok in pieces
# -------------------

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
  Fix0(Ks.Ids0(), 120, S.Made.ss(28n, First()))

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

def clean.fix.open(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> {Clean(Fix(a, lane, more, t)) == Fix0(Ids(), Label(), S.Made.ss(28n, First())) : F.Fix}:
  {==}

def clean.fix(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> {Clean(Fix(a, lane, more, t)) == F0() : F.Fix}:
  Equal.trans(F.Fix, Clean(Fix(a, lane, more, t)), Fix0(Ids(), Label(), S.Made.ss(28n, First())), F0(),
    clean.fix.open(a, lane, more, t),
    Equal.trans(F.Fix, Fix0(Ids(), Label(), S.Made.ss(28n, First())), Fix0(Ks.Ids0(), Label(), S.Made.ss(28n, First())), F0(),
      Equal.cong(Sh.Ids, F.Fix, ids => Fix0(ids, Label(), S.Made.ss(28n, First())), Ids(), Ks.Ids0(), ids.is()),
      Equal.cong(U32, F.Fix, n0 => Fix0(Ks.Ids0(), n0, S.Made.ss(28n, First())), Label(), 120, label.is())))

def ok.seq(c: Sh.Code, +k: Sh.Code, +f: F.Fix, +n: U32, +hc: Yes(C.Code.ok(c, False{}, f, n)), hk: Yes(C.Code.ok(k, False{}, f, Tt.Code.next(c, n)))) ->
  Yes(C.Code.ok(Ks.Seq(c, k), False{}, f, n)):
  match c:
    case Sh.Code.end{}:
      hk
    case Sh.Code.set{+v, +e, +d}:
      +n2 = Tt.Exp.next(e, n)
      +c1 = X.Exp.ok(e, f, n, Nil{})
      +c2 = Sl.Var.ok(F.Fix.ss(f), 0, v)
      +c3 = C.Code.ok(d, False{}, f, n2)
      +k2 = K.and.r(c1, c2 && c3, hc)
      K.and.i(c1, c2 && C.Code.ok(Ks.Seq(d, k), False{}, f, n2), K.and.l(c1, c2 && c3, hc),
        K.and.i(c2, C.Code.ok(Ks.Seq(d, k), False{}, f, n2), K.and.l(c2, c3, k2), ok.seq(d, k, f, n2, K.and.r(c2, c3, k2), hk)))
    case Sh.Code.put{+b, +i, +e, +d}:
      +j = Tt.Exp.next(i, n)
      +p = Tt.Exp.next(e, j)
      +a = Tt.Exp.id(i, F.Fix.ids(f), n)
      +c1 = X.Exp.ok(i, f, n, Nil{})
      +c2 = X.Exp.ok(e, f, j, [a])
      +c3 = F.New(p, F.Fix.n0(f), [Tt.Exp.id(e, F.Fix.ids(f), j), a])
      +c4 = E.Buf.ok(4n, 0, b)
      +c5 = E.Const.ok(f, 0)
      +c6 = C.Code.ok(d, False{}, f, U32.inc(p))
      +k2 = K.and.r(c1, c2 && (c3 && (c4 && (c5 && c6))), hc)
      +k3 = K.and.r(c2, c3 && (c4 && (c5 && c6)), k2)
      +k4 = K.and.r(c3, c4 && (c5 && c6), k3)
      +k5 = K.and.r(c4, c5 && c6, k4)
      K.and.i(c1, c2 && (c3 && (c4 && (c5 && C.Code.ok(Ks.Seq(d, k), False{}, f, U32.inc(p))))), K.and.l(c1, c2 && (c3 && (c4 && (c5 && c6))), hc),
        K.and.i(c2, c3 && (c4 && (c5 && C.Code.ok(Ks.Seq(d, k), False{}, f, U32.inc(p)))), K.and.l(c2, c3 && (c4 && (c5 && c6)), k2),
          K.and.i(c3, c4 && (c5 && C.Code.ok(Ks.Seq(d, k), False{}, f, U32.inc(p))), K.and.l(c3, c4 && (c5 && c6), k3),
            K.and.i(c4, c5 && C.Code.ok(Ks.Seq(d, k), False{}, f, U32.inc(p)), K.and.l(c4, c5 && c6, k4),
              K.and.i(c5, C.Code.ok(Ks.Seq(d, k), False{}, f, U32.inc(p)), K.and.l(c5, c6, k5), ok.seq(d, k, f, U32.inc(p), K.and.r(c5, c6, k5), hk))))))
    case Sh.Code.if{+e, +a, +b, +d}:
      +l = Tt.Exp.next(e, n)
      +na = U32.add(l, 4)
      +nb = Tt.Code.next(a, na)
      +nd = Tt.Code.next(b, nb)
      +c1 = X.Exp.ok(e, f, n, Nil{})
      +c2 = F.New(U32.add(l, 3), F.Fix.n0(f), [Tt.Exp.id(e, F.Fix.ids(f), n)])
      +c3 = E.Const.ok(f, 0)
      +c4 = C.Code.ok(a, False{}, f, na)
      +c5 = C.Code.ok(b, False{}, f, nb)
      +c6 = C.Code.ok(d, False{}, f, nd)
      +k2 = K.and.r(c1, c2 && (c3 && (c4 && (c5 && c6))), hc)
      +k3 = K.and.r(c2, c3 && (c4 && (c5 && c6)), k2)
      +k4 = K.and.r(c3, c4 && (c5 && c6), k3)
      +k5 = K.and.r(c4, c5 && c6, k4)
      K.and.i(c1, c2 && (c3 && (c4 && (c5 && C.Code.ok(Ks.Seq(d, k), False{}, f, nd)))), K.and.l(c1, c2 && (c3 && (c4 && (c5 && c6))), hc),
        K.and.i(c2, c3 && (c4 && (c5 && C.Code.ok(Ks.Seq(d, k), False{}, f, nd))), K.and.l(c2, c3 && (c4 && (c5 && c6)), k2),
          K.and.i(c3, c4 && (c5 && C.Code.ok(Ks.Seq(d, k), False{}, f, nd)), K.and.l(c3, c4 && (c5 && c6), k3),
            K.and.i(c4, c5 && C.Code.ok(Ks.Seq(d, k), False{}, f, nd), K.and.l(c4, c5 && c6, k4),
              K.and.i(c5, C.Code.ok(Ks.Seq(d, k), False{}, f, nd), K.and.l(c5, c6, k5), ok.seq(d, k, f, nd, K.and.r(c5, c6, k5), hk))))))
    case Sh.Code.switch{+e, +cs, +d}:
      +na = Tt.Cases.count(cs, U32.inc(Tt.Exp.next(e, n)))
      +nd = Tt.Code.next(cs, na)
      +c1 = X.Exp.ok(e, f, n, Nil{})
      +c2 = C.Code.ok(cs, True{}, f, na)
      +c3 = C.Code.ok(d, False{}, f, nd)
      +k2 = K.and.r(c1, c2 && c3, hc)
      K.and.i(c1, c2 && C.Code.ok(Ks.Seq(d, k), False{}, f, nd), K.and.l(c1, c2 && c3, hc),
        K.and.i(c2, C.Code.ok(Ks.Seq(d, k), False{}, f, nd), K.and.l(c2, c3, k2), ok.seq(d, k, f, nd, K.and.r(c2, c3, k2), hk)))
    case Sh.Code.case{+a, +cs}:
      K.ff(Yes(C.Code.ok(Sh.Code.case{a, Ks.Seq(cs, k)}, False{}, f, n)), hc)

def ok.cases.app(xs: List<&2, Ma.Op>, +ys: List<&2, Ma.Op>, +f: F.Fix, +n: U32,
  +hx: Yes(C.Code.ok(Ma.Ops.cases(xs), True{}, f, n)),
  hy: Yes(C.Code.ok(Ma.Ops.cases(ys), True{}, f, Tt.Code.next(Ma.Ops.cases(xs), n)))) ->
  Yes(C.Code.ok(Ma.Ops.cases(List.append(&2, Ma.Op, xs, ys)), True{}, f, n)):
  match xs:
    case Nil{}:
      hy
    case Con{+o, +rest}:
      +na = Tt.Code.next(Ma.Op.code(o), n)
      +c1 = C.Code.ok(Ma.Op.code(o), False{}, f, n)
      +c2 = C.Code.ok(Ma.Ops.cases(rest), True{}, f, na)
      K.and.i(c1, C.Code.ok(Ma.Ops.cases(List.append(&2, Ma.Op, rest, ys)), True{}, f, na), K.and.l(c1, c2, hx),
        ok.cases.app(rest, ys, f, na, K.and.r(c1, c2, hx), hy))

def ok.if(+e: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +f: F.Fix, +n: U32,
  +he: Yes(X.Exp.ok(e, f, n, Nil{}) && (F.New(U32.add(Tt.Exp.next(e, n), 3), F.Fix.n0(f), [Tt.Exp.id(e, F.Fix.ids(f), n)]) && E.Const.ok(f, 0))),
  ha: Yes(C.Code.ok(a, False{}, f, U32.add(Tt.Exp.next(e, n), 4))),
  hb: Yes(C.Code.ok(b, False{}, f, Tt.Code.next(a, U32.add(Tt.Exp.next(e, n), 4)))),
  hd: Yes(C.Code.ok(d, False{}, f, Tt.Code.next(b, Tt.Code.next(a, U32.add(Tt.Exp.next(e, n), 4)))))) ->
  Yes(C.Code.ok(Sh.Code.if{e, a, b, d}, False{}, f, n)):
  +l = Tt.Exp.next(e, n)
  +na = U32.add(l, 4)
  +nb = Tt.Code.next(a, na)
  +nd = Tt.Code.next(b, nb)
  +c1 = X.Exp.ok(e, f, n, Nil{})
  +c2 = F.New(U32.add(l, 3), F.Fix.n0(f), [Tt.Exp.id(e, F.Fix.ids(f), n)])
  +c3 = E.Const.ok(f, 0)
  +k2 = K.and.r(c1, c2 && c3, he)
  K.and.i(c1, c2 && (c3 && (C.Code.ok(a, False{}, f, na) && (C.Code.ok(b, False{}, f, nb) && C.Code.ok(d, False{}, f, nd)))), K.and.l(c1, c2 && c3, he),
    K.and.i(c2, c3 && (C.Code.ok(a, False{}, f, na) && (C.Code.ok(b, False{}, f, nb) && C.Code.ok(d, False{}, f, nd))), K.and.l(c2, c3, k2),
      K.and.i(c3, C.Code.ok(a, False{}, f, na) && (C.Code.ok(b, False{}, f, nb) && C.Code.ok(d, False{}, f, nd)), K.and.r(c2, c3, k2),
        K.and.i(C.Code.ok(a, False{}, f, na), C.Code.ok(b, False{}, f, nb) && C.Code.ok(d, False{}, f, nd), ha,
          K.and.i(C.Code.ok(b, False{}, f, nb), C.Code.ok(d, False{}, f, nd), hb, hd)))))

def ok.code.eq(+c1: Sh.Code, +c2: Sh.Code, +ic: Bool, +f: F.Fix, +n: U32, e: {c1 == c2 : Sh.Code}, h: Yes(C.Code.ok(c2, ic, f, n))) -> Yes(C.Code.ok(c1, ic, f, n)):
  Equal.trans(Bool, C.Code.ok(c1, ic, f, n), C.Code.ok(c2, ic, f, n), True{}, Equal.cong(Sh.Code, Bool, c => C.Code.ok(c, ic, f, n), c1, c2, e), h)

def ok.code.at(+c: Sh.Code, +ic: Bool, +f: F.Fix, +n1: U32, +n2: U32, e: {n1 == n2 : U32}, h: Yes(C.Code.ok(c, ic, f, n2))) -> Yes(C.Code.ok(c, ic, f, n1)):
  Equal.trans(Bool, C.Code.ok(c, ic, f, n1), C.Code.ok(c, ic, f, n2), True{}, Equal.cong(U32, Bool, n => C.Code.ok(c, ic, f, n), n1, n2, e), h)

def ok.vars() -> Yes(C.Vars.ok(F0())):
  {==}

def ok.a() -> Yes(C.Code.ok(A(Ma.Machine.shader()), False{}, F0(), 121)):
  {==}

def ok.loop.head() -> Yes(X.Exp.ok(T(Ma.Machine.shader()), F0(), U32.add(155, 4), Nil{}) && (F.New(Tt.Exp.next(T(Ma.Machine.shader()), U32.add(155, 4)), F.Fix.n0(F0()), [Tt.Exp.id(T(Ma.Machine.shader()), F.Fix.ids(F0()), U32.add(155, 4))]) && E.Const.ok(F0(), 0))):
  {==}

def ok.turn.head() -> Yes(C.Code.ok(Ks.Turn.head(), False{}, F0(), 161)):
  {==}

def ok.sw.e() -> Yes(X.Exp.ok(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), F0(), 301, Nil{})):
  {==}

def ok.ops1() -> Yes(C.Code.ok(Ma.Ops.cases(Ks.Ops1()), True{}, F0(), 375)):
  {==}

def ok.ops2() -> Yes(C.Code.ok(Ma.Ops.cases(Ks.Ops2()), True{}, F0(), 491)):
  {==}

def ok.ops3() -> Yes(C.Code.ok(Ma.Ops.cases(Ks.Ops3()), True{}, F0(), 692)):
  {==}

def ok.ops4() -> Yes(C.Code.ok(Ma.Ops.cases(Ks.Ops4()), True{}, F0(), 809)):
  {==}

def ok.ops.all() -> Yes(C.Code.ok(Ma.Ops.cases(Ma.Ops.all()), True{}, F0(), 375)):
  +os234 = List.append(&2, Ma.Op, Ks.Ops2(), List.append(&2, Ma.Op, Ks.Ops3(), Ks.Ops4()))
  +os34 = List.append(&2, Ma.Op, Ks.Ops3(), Ks.Ops4())
  +os1234 = List.append(&2, Ma.Op, Ks.Ops1(), os234)
  ok.code.eq(Ma.Ops.cases(Ma.Ops.all()), Ma.Ops.cases(os1234), True{}, F0(), 375,
    Equal.cong(List<&2, Ma.Op>, Sh.Code, xs => Ma.Ops.cases(xs), Ma.Ops.all(), os1234, Ks.ops.split()),
    ok.cases.app(Ks.Ops1(), os234, F0(), 375, ok.ops1(),
      ok.code.at(Ma.Ops.cases(os234), True{}, F0(), Tt.Code.next(Ma.Ops.cases(Ks.Ops1()), 375), 491, {==},
        ok.cases.app(Ks.Ops2(), os34, F0(), 491, ok.ops2(),
          ok.code.at(Ma.Ops.cases(os34), True{}, F0(), Tt.Code.next(Ma.Ops.cases(Ks.Ops2()), 491), 692, {==},
            ok.cases.app(Ks.Ops3(), Ks.Ops4(), F0(), 692, ok.ops3(),
              ok.code.at(Ma.Ops.cases(Ks.Ops4()), True{}, F0(), Tt.Code.next(Ma.Ops.cases(Ks.Ops3()), 692), 809, {==}, ok.ops4())))))))

def ok.t1.e() -> Yes(X.Exp.ok(Ks.Tested.e1(), F0(), 1047, Nil{}) && (F.New(U32.add(Tt.Exp.next(Ks.Tested.e1(), 1047), 3), F.Fix.n0(F0()), [Tt.Exp.id(Ks.Tested.e1(), F.Fix.ids(F0()), 1047)]) && E.Const.ok(F0(), 0))):
  {==}

def ok.t1.a() -> Yes(C.Code.ok(Ks.Tested.b1(), False{}, F0(), 1055)):
  {==}

def ok.t2.e() -> Yes(X.Exp.ok(Ks.Tested.e2(), F0(), 1067, Nil{}) && (F.New(U32.add(Tt.Exp.next(Ks.Tested.e2(), 1067), 3), F.Fix.n0(F0()), [Tt.Exp.id(Ks.Tested.e2(), F.Fix.ids(F0()), 1067)]) && E.Const.ok(F0(), 0))):
  {==}

def ok.f1.e() -> Yes(X.Exp.ok(Ma.Until(1), F0(), 1075, Nil{}) && (F.New(U32.add(Tt.Exp.next(Ma.Until(1), 1075), 3), F.Fix.n0(F0()), [Tt.Exp.id(Ma.Until(1), F.Fix.ids(F0()), 1075)]) && E.Const.ok(F0(), 0))):
  {==}

def ok.fadd() -> Yes(C.Code.ok(Ks.Fl.add(), False{}, F0(), 1083)):
  {==}

def ok.f2.e() -> Yes(X.Exp.ok(Ma.Until(3), F0(), 1383, Nil{}) && (F.New(U32.add(Tt.Exp.next(Ma.Until(3), 1383), 3), F.Fix.n0(F0()), [Tt.Exp.id(Ma.Until(3), F.Fix.ids(F0()), 1383)]) && E.Const.ok(F0(), 0))):
  {==}

def ok.ftimes() -> Yes(C.Code.ok(Ks.Fl.times(), False{}, F0(), 1391)):
  {==}

def ok.f3.e() -> Yes(X.Exp.ok(Ma.Until(4), F0(), 1829, Nil{}) && (F.New(U32.add(Tt.Exp.next(Ma.Until(4), 1829), 3), F.Fix.n0(F0()), [Tt.Exp.id(Ma.Until(4), F.Fix.ids(F0()), 1829)]) && E.Const.ok(F0(), 0))):
  {==}

def ok.froot() -> Yes(C.Code.ok(Ma.Float.root(), False{}, F0(), 1837)):
  {==}

def ok.frest() -> Yes(C.Code.ok(Ks.Fl.rest(), False{}, F0(), 2505)):
  {==}

def ok.fgive() -> Yes(C.Code.ok(Ma.Give(), False{}, F0(), 2667)):
  {==}

def ok.given() -> Yes(C.Code.ok(Ma.Given(), False{}, F0(), 2667)):
  {==}

def ok.tail() -> Yes(C.Code.ok(Ks.Turn.tail(), False{}, F0(), 2698)):
  {==}

def ok.sw(+e: Sh.Exp, +cs: Sh.Code, +d: Sh.Code, +f: F.Fix, +n: U32,
  he: Yes(X.Exp.ok(e, f, n, Nil{})),
  hcs: Yes(C.Code.ok(cs, True{}, f, Tt.Cases.count(cs, U32.inc(Tt.Exp.next(e, n))))),
  hd: Yes(C.Code.ok(d, False{}, f, Tt.Code.next(cs, Tt.Cases.count(cs, U32.inc(Tt.Exp.next(e, n))))))) ->
  Yes(C.Code.ok(Sh.Code.switch{e, cs, d}, False{}, f, n)):
  +na = Tt.Cases.count(cs, U32.inc(Tt.Exp.next(e, n)))
  +nd = Tt.Code.next(cs, na)
  K.and.i(X.Exp.ok(e, f, n, Nil{}), C.Code.ok(cs, True{}, f, na) && C.Code.ok(d, False{}, f, nd), he,
    K.and.i(C.Code.ok(cs, True{}, f, na), C.Code.ok(d, False{}, f, nd), hcs, hd))

def ok.loop(+t: Sh.Exp, +b: Sh.Code, +f: F.Fix, +h: U32,
  +he: Yes(X.Exp.ok(t, f, U32.add(h, 4), Nil{}) && (F.New(Tt.Exp.next(t, U32.add(h, 4)), F.Fix.n0(f), [Tt.Exp.id(t, F.Fix.ids(f), U32.add(h, 4))]) && E.Const.ok(f, 0))),
  hb: Yes(C.Code.ok(b, False{}, f, U32.inc(Tt.Exp.next(t, U32.add(h, 4)))))) ->
  Yes(Lo.Loop.ok(t, b, f, h)):
  +n = U32.add(h, 4)
  +y = Tt.Exp.next(t, n)
  +c1 = X.Exp.ok(t, f, n, Nil{})
  +c2 = F.New(y, F.Fix.n0(f), [Tt.Exp.id(t, F.Fix.ids(f), n)])
  +c3 = E.Const.ok(f, 0)
  +k2 = K.and.r(c1, c2 && c3, he)
  K.and.i(c1, c2 && (c3 && C.Code.ok(b, False{}, f, U32.inc(y))), K.and.l(c1, c2 && c3, he),
    K.and.i(c2, c3 && C.Code.ok(b, False{}, f, U32.inc(y)), K.and.l(c2, c3, k2),
      K.and.i(c3, C.Code.ok(b, False{}, f, U32.inc(y)), K.and.r(c2, c3, k2), hb)))

def ok.shader(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +f: F.Fix, +l: U32,
  hv: Yes(C.Vars.ok(f)),
  ha: Yes(C.Code.ok(a, False{}, f, U32.inc(l))),
  hl: Yes(Lo.Loop.ok(t, b, f, Tt.Code.next(a, U32.inc(l)))),
  hc: Yes(C.Code.ok(c, False{}, f, Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(Tt.Code.next(a, U32.inc(l)), 4))))))) ->
  Yes(S.Shader.ok(a, t, b, c, f, l)):
  +na = U32.inc(l)
  +h = Tt.Code.next(a, na)
  +nb = U32.inc(Tt.Exp.next(t, U32.add(h, 4)))
  +nc = Tt.Code.next(b, nb)
  K.and.i(C.Vars.ok(f), C.Code.ok(a, False{}, f, na) && (Lo.Loop.ok(t, b, f, h) && C.Code.ok(c, False{}, f, nc)), hv,
    K.and.i(C.Code.ok(a, False{}, f, na), Lo.Loop.ok(t, b, f, h) && C.Code.ok(c, False{}, f, nc), ha,
      K.and.i(Lo.Loop.ok(t, b, f, h), C.Code.ok(c, False{}, f, nc), hl, hc)))

def ok.floats() -> Yes(C.Code.ok(Ma.Floats(), False{}, F0(), 1075)):
  +c_b3 : Sh.Code = Sh.Code.if{Ma.Until(4), Ma.Float.root(), Ks.Fl.rest(), Ma.End()}
  +c_b2 : Sh.Code = Sh.Code.if{Ma.Until(3), Ks.Fl.times(), Ks.Fl.b3(), Ma.End()}
  +h_b3 : Yes(C.Code.ok(Ks.Fl.b3(), False{}, F0(), 1829)) =
    ok.code.eq(Ks.Fl.b3(), c_b3, False{}, F0(), 1829, {==},
      ok.if(Ma.Until(4), Ma.Float.root(), Ks.Fl.rest(), Ma.End(), F0(), 1829, ok.f3.e(),
        ok.code.at(Ma.Float.root(), False{}, F0(), U32.add(Tt.Exp.next(Ma.Until(4), 1829), 4), 1837, {==}, ok.froot()),
        ok.code.at(Ks.Fl.rest(), False{}, F0(), Tt.Code.next(Ma.Float.root(), U32.add(Tt.Exp.next(Ma.Until(4), 1829), 4)), 2505, {==}, ok.frest()),
        {==}))
  +h_b2 : Yes(C.Code.ok(Ks.Fl.b2(), False{}, F0(), 1383)) =
    ok.code.eq(Ks.Fl.b2(), c_b2, False{}, F0(), 1383, {==},
      ok.if(Ma.Until(3), Ks.Fl.times(), Ks.Fl.b3(), Ma.End(), F0(), 1383, ok.f2.e(),
        ok.code.at(Ks.Fl.times(), False{}, F0(), U32.add(Tt.Exp.next(Ma.Until(3), 1383), 4), 1391, {==}, ok.ftimes()),
        ok.code.at(Ks.Fl.b3(), False{}, F0(), Tt.Code.next(Ks.Fl.times(), U32.add(Tt.Exp.next(Ma.Until(3), 1383), 4)), 1829, {==}, h_b3),
        {==}))
  ok.code.eq(Ma.Floats(), Sh.Code.if{Ma.Until(1), Ks.Fl.add(), Ks.Fl.b2(), Ma.Give()}, False{}, F0(), 1075, Ks.floats.eq(),
    ok.if(Ma.Until(1), Ks.Fl.add(), Ks.Fl.b2(), Ma.Give(), F0(), 1075, ok.f1.e(),
      ok.code.at(Ks.Fl.add(), False{}, F0(), U32.add(Tt.Exp.next(Ma.Until(1), 1075), 4), 1083, {==}, ok.fadd()),
      ok.code.at(Ks.Fl.b2(), False{}, F0(), Tt.Code.next(Ks.Fl.add(), U32.add(Tt.Exp.next(Ma.Until(1), 1075), 4)), 1383, {==}, h_b2),
      ok.code.at(Ma.Give(), False{}, F0(), Tt.Code.next(Ks.Fl.b2(), Tt.Code.next(Ks.Fl.add(), U32.add(Tt.Exp.next(Ma.Until(1), 1075), 4))), 2667, {==}, ok.fgive())))

def ok.tested() -> Yes(C.Code.ok(Ma.Tested(Ks.Turn.tail()), False{}, F0(), 1047)):
  +b2 : Sh.Code = Sh.Code.if{Ks.Tested.e2(), Ma.End(), Ma.Floats(), Ma.Given()}
  ok.code.eq(Ma.Tested(Ks.Turn.tail()), Sh.Code.if{Ks.Tested.e1(), Ks.Tested.b1(), b2, Ks.Turn.tail()}, False{}, F0(), 1047, Ks.tested.eq(),
    ok.if(Ks.Tested.e1(), Ks.Tested.b1(), b2, Ks.Turn.tail(), F0(), 1047, ok.t1.e(),
      ok.code.at(Ks.Tested.b1(), False{}, F0(), U32.add(Tt.Exp.next(Ks.Tested.e1(), 1047), 4), 1055, {==}, ok.t1.a()),
      ok.code.at(b2, False{}, F0(), Tt.Code.next(Ks.Tested.b1(), U32.add(Tt.Exp.next(Ks.Tested.e1(), 1047), 4)), 1067, {==},
        ok.if(Ks.Tested.e2(), Ma.End(), Ma.Floats(), Ma.Given(), F0(), 1067, ok.t2.e(), {==},
          ok.code.at(Ma.Floats(), False{}, F0(), Tt.Code.next(Ma.End(), U32.add(Tt.Exp.next(Ks.Tested.e2(), 1067), 4)), 1075, {==}, ok.floats()),
          ok.code.at(Ma.Given(), False{}, F0(), Tt.Code.next(Ma.Floats(), Tt.Code.next(Ma.End(), U32.add(Tt.Exp.next(Ks.Tested.e2(), 1067), 4))), 2667, {==}, ok.given()))),
      ok.code.at(Ks.Turn.tail(), False{}, F0(), Tt.Code.next(b2, Tt.Code.next(Ks.Tested.b1(), U32.add(Tt.Exp.next(Ks.Tested.e1(), 1047), 4))), 2698, {==}, ok.tail())))

def ok.turn() -> Yes(C.Code.ok(Ma.Turn(), False{}, F0(), 161)):
  +e = Ma.And(Ma.V(Ma.Code()), Ma.K(127))
  +cs = Ma.Ops.cases(Ma.Ops.all())
  +d = Ma.Tested(Ks.Turn.tail())
  +sw : Sh.Code = Sh.Code.switch{e, cs, d}
  +sw_na = Tt.Cases.count(cs, U32.inc(Tt.Exp.next(e, 301)))
  +sw_nd = Tt.Code.next(cs, sw_na)
  +h_sw : Yes(C.Code.ok(Ks.Turn.sw(), False{}, F0(), 301)) =
    ok.code.eq(Ks.Turn.sw(), sw, False{}, F0(), 301, Ks.turn.sw.eq(),
      ok.sw(e, cs, d, F0(), 301, ok.sw.e(),
        ok.code.at(cs, True{}, F0(), sw_na, 375, {==}, ok.ops.all()),
        ok.code.at(d, False{}, F0(), sw_nd, 1047, {==}, ok.tested())))
  ok.code.eq(Ma.Turn(), Ks.Seq(Ks.Turn.head(), Ks.Turn.sw()), False{}, F0(), 161, Ks.turn.split(),
    ok.seq(Ks.Turn.head(), Ks.Turn.sw(), F0(), 161, ok.turn.head(),
      ok.code.at(Ks.Turn.sw(), False{}, F0(), Tt.Code.next(Ks.Turn.head(), 161), 301, {==}, h_sw)))

def ok.z() -> Yes(C.Code.ok(Z(Ma.Machine.shader()), False{}, F0(), 2706)):
  {==}

def ok.closed() -> Yes(S.Shader.ok(A(Ma.Machine.shader()), T(Ma.Machine.shader()), B(Ma.Machine.shader()), Z(Ma.Machine.shader()), F0(), 120)):
  +na : U32 = U32.inc(120)
  +h = Tt.Code.next(A(Ma.Machine.shader()), na)
  +nb = U32.inc(Tt.Exp.next(T(Ma.Machine.shader()), U32.add(h, 4)))
  +nc = Tt.Code.next(B(Ma.Machine.shader()), nb)
  +h_b : Yes(C.Code.ok(B(Ma.Machine.shader()), False{}, F0(), 161)) =
    ok.code.eq(B(Ma.Machine.shader()), Ma.Turn(), False{}, F0(), 161, {==}, ok.turn())
  +loop_155 : Yes(Lo.Loop.ok(T(Ma.Machine.shader()), B(Ma.Machine.shader()), F0(), 155)) =
    ok.loop(T(Ma.Machine.shader()), B(Ma.Machine.shader()), F0(), 155, ok.loop.head(),
      ok.code.at(B(Ma.Machine.shader()), False{}, F0(), U32.inc(Tt.Exp.next(T(Ma.Machine.shader()), U32.add(155, 4))), 161, {==}, h_b))
  +loop_ok : Yes(Lo.Loop.ok(T(Ma.Machine.shader()), B(Ma.Machine.shader()), F0(), h)) =
    Equal.trans(Bool, Lo.Loop.ok(T(Ma.Machine.shader()), B(Ma.Machine.shader()), F0(), h), Lo.Loop.ok(T(Ma.Machine.shader()), B(Ma.Machine.shader()), F0(), 155), True{},
      Equal.cong(U32, Bool, x => Lo.Loop.ok(T(Ma.Machine.shader()), B(Ma.Machine.shader()), F0(), x), h, 155, {==}), loop_155)
  ok.shader(A(Ma.Machine.shader()), T(Ma.Machine.shader()), B(Ma.Machine.shader()), Z(Ma.Machine.shader()), F0(), 120,
    ok.vars(),
    ok.code.at(A(Ma.Machine.shader()), False{}, F0(), na, 121, {==}, ok.a()),
    loop_ok,
    ok.code.at(Z(Ma.Machine.shader()), False{}, F0(), nc, 2706, {==}, ok.z()))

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

# Fresh labels
# ------------

def Free.u(m: Maybe<&2, Unit>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{_}:
      False{}

def Units(t: Tr.Tree<Sx.Block>) -> Tr.Tree<Unit>:
  match t:
    case Tr.Tree.none{}:
      Tr.Tree.none{}
    case Tr.Tree.leaf{_}:
      Tr.Tree.leaf{Unit{}}
    case Tr.Tree.node{lo, hi}:
      Tr.Tree.node{Units(lo), Units(hi)}

def units.get.go(d: Nat, k: Word(d), t: Tr.Tree<Sx.Block>) -> {La.Free(Tr.Tree.get.go(Sx.Block, d, k, t)) == Free.u(Tr.Tree.get.go(Unit, d, k, Units(t))) : Bool}:
  match d k t:
    case 0n _ Tr.Tree.none{}:
      {==}
    case 0n _ Tr.Tree.leaf{_}:
      {==}
    case 0n _ Tr.Tree.node{_, _}:
      {==}
    case 1n+p WCon{False{}, r} Tr.Tree.node{lo, _}:
      units.get.go(p, r, lo)
    case 1n+p WCon{True{}, r} Tr.Tree.node{_, hi}:
      units.get.go(p, r, hi)
    case 1n+_ WCon{False{}, _} Tr.Tree.none{}:
      {==}
    case 1n+_ WCon{True{}, _} Tr.Tree.none{}:
      {==}
    case 1n+_ WCon{False{}, _} Tr.Tree.leaf{_}:
      {==}
    case 1n+_ WCon{True{}, _} Tr.Tree.leaf{_}:
      {==}

def units.get(t: Tr.Tree<Sx.Block>, k: U32) -> {La.Free(Tr.Tree.get(Sx.Block, t, k)) == Free.u(Tr.Tree.get(Unit, Units(t), k)) : Bool}:
  match k:
    case U32{w}:
      units.get.go(32n, w, t)

def units.set.go(d: Nat, k: Word(d), +x: Sx.Block, t: Tr.Tree<Sx.Block>) -> {Units(Tr.Tree.set.go(Sx.Block, d, k, x, t)) == Tr.Tree.set.go(Unit, d, k, Unit{}, Units(t)) : Tr.Tree<Unit>}:
  match d k t:
    case 0n _ _:
      {==}
    case 1n++p WCon{False{}, +r} Tr.Tree.node{lo, +hi}:
      Equal.cong(Tr.Tree<Unit>, Tr.Tree<Unit>, z => Tr.Tree.node{z, Units(hi)}, Units(Tr.Tree.set.go(Sx.Block, p, r, x, lo)), Tr.Tree.set.go(Unit, p, r, Unit{}, Units(lo)), units.set.go(p, r, x, lo))
    case 1n++p WCon{True{}, +r} Tr.Tree.node{+lo, hi}:
      Equal.cong(Tr.Tree<Unit>, Tr.Tree<Unit>, z => Tr.Tree.node{Units(lo), z}, Units(Tr.Tree.set.go(Sx.Block, p, r, x, hi)), Tr.Tree.set.go(Unit, p, r, Unit{}, Units(hi)), units.set.go(p, r, x, hi))
    case 1n++p WCon{False{}, +r} Tr.Tree.none{}:
      Equal.cong(Tr.Tree<Unit>, Tr.Tree<Unit>, z => Tr.Tree.node{z, Tr.Tree.none{}}, Units(Tr.Tree.set.go(Sx.Block, p, r, x, Tr.Tree.none{})), Tr.Tree.set.go(Unit, p, r, Unit{}, Tr.Tree.none{}), units.set.go(p, r, x, Tr.Tree.none{}))
    case 1n++p WCon{True{}, +r} Tr.Tree.none{}:
      Equal.cong(Tr.Tree<Unit>, Tr.Tree<Unit>, z => Tr.Tree.node{Tr.Tree.none{}, z}, Units(Tr.Tree.set.go(Sx.Block, p, r, x, Tr.Tree.none{})), Tr.Tree.set.go(Unit, p, r, Unit{}, Tr.Tree.none{}), units.set.go(p, r, x, Tr.Tree.none{}))
    case 1n++p WCon{False{}, +r} Tr.Tree.leaf{_}:
      Equal.cong(Tr.Tree<Unit>, Tr.Tree<Unit>, z => Tr.Tree.node{z, Tr.Tree.none{}}, Units(Tr.Tree.set.go(Sx.Block, p, r, x, Tr.Tree.none{})), Tr.Tree.set.go(Unit, p, r, Unit{}, Tr.Tree.none{}), units.set.go(p, r, x, Tr.Tree.none{}))
    case 1n++p WCon{True{}, +r} Tr.Tree.leaf{_}:
      Equal.cong(Tr.Tree<Unit>, Tr.Tree<Unit>, z => Tr.Tree.node{Tr.Tree.none{}, z}, Units(Tr.Tree.set.go(Sx.Block, p, r, x, Tr.Tree.none{})), Tr.Tree.set.go(Unit, p, r, Unit{}, Tr.Tree.none{}), units.set.go(p, r, x, Tr.Tree.none{}))

def units.with(b: Sx.Block, t: Tr.Tree<Sx.Block>) -> {Units(La.With(b, t)) == Tr.Tree.set(Unit, Units(t), C.Label(b), Unit{}) : Tr.Tree<Unit>}:
  match b:
    case Sx.Block{U32{+w}, +ps, +code, +g, +e}:
      units.set.go(32n, w, Sx.Block{U32{w}, ps, code, g, e}, t)

def Labels(bs: List<&2, Sx.Block>) -> List<&2, U32>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{b, rest}:
      Con{C.Label(b), Labels(rest)}

def Fresh.u(ls: List<&2, U32>, +t: Tr.Tree<Unit>) -> Bool:
  match ls:
    case Nil{}:
      True{}
    case Con{+l, rest}:
      Free.u(Tr.Tree.get(Unit, t, l)) && Fresh.u(rest, Tr.Tree.set(Unit, t, l, Unit{}))

def fresh.eq(bs: List<&2, Sx.Block>, +t: Tr.Tree<Sx.Block>) -> {La.Fresh(bs, t) == Fresh.u(Labels(bs), Units(t)) : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      and.eq(La.Free(Tr.Tree.get(Sx.Block, t, C.Label(b))), Free.u(Tr.Tree.get(Unit, Units(t), C.Label(b))),
        La.Fresh(rest, La.With(b, t)), Fresh.u(Labels(rest), Tr.Tree.set(Unit, Units(t), C.Label(b), Unit{})),
        units.get(t, C.Label(b)),
        Equal.trans(Bool, La.Fresh(rest, La.With(b, t)), Fresh.u(Labels(rest), Units(La.With(b, t))), Fresh.u(Labels(rest), Tr.Tree.set(Unit, Units(t), C.Label(b), Unit{})),
          fresh.eq(rest, La.With(b, t)),
          Equal.cong(Tr.Tree<Unit>, Bool, u => Fresh.u(Labels(rest), u), Units(La.With(b, t)), Tr.Tree.set(Unit, Units(t), C.Label(b), Unit{}), units.with(b, t))))

def label.block(+l: U32, t: Tt.Tail) -> {C.Label(Tt.Tail.block(l, t)) == l : U32}:
  match t:
    case Tt.Tail{_, _, _}:
      {==}

def Code.labels(c: Sh.Code, +n: U32, +j: U32, rest: List<&2, U32>) -> List<&2, U32>:
  match c:
    case Sh.Code.end{}:
      rest
    case Sh.Code.set{_, e, d}:
      Code.labels(d, Tt.Exp.next(e, n), j, rest)
    case Sh.Code.put{_, i, e, d}:
      Code.labels(d, U32.inc(Tt.Exp.next(e, Tt.Exp.next(i, n))), j, rest)
    case Sh.Code.if{e, +a, +b, +d}:
      +l = Tt.Exp.next(e, n)
      +na = U32.add(l, 4)
      +nb = Tt.Code.next(a, na)
      +nd = Tt.Code.next(b, nb)
      Con{U32.add(l, 1), Code.labels(a, na, j, Con{U32.add(l, 2), Code.labels(b, nb, j, Con{l, Code.labels(d, nd, j, rest)})})}
    case Sh.Code.switch{e, +cs, +d}:
      +l = Tt.Exp.next(e, n)
      +na = Tt.Cases.count(cs, U32.inc(l))
      +nd = Tt.Code.next(cs, na)
      Code.labels(cs, na, l, Con{l, Code.labels(d, nd, j, rest)})
    case Sh.Code.case{+a, cs}:
      Con{U32.inc(j), Code.labels(a, n, j, Code.labels(cs, Tt.Code.next(a, n), U32.inc(j), rest))}

def con.eq(+x1: U32, +x2: U32, +r1: List<&2, U32>, +r2: List<&2, U32>, hx: {x1 == x2 : U32}, hr: {r1 == r2 : List<&2, U32>}) -> {Con{x1, r1} == Con{x2, r2} : List<&2, U32>}:
  Equal.trans(List<&2, U32>, Con{x1, r1}, Con{x2, r1}, Con{x2, r2},
    Equal.cong(U32, List<&2, U32>, x => Con{x, r1}, x1, x2, hx),
    Equal.cong(List<&2, U32>, List<&2, U32>, r => Con{x2, r}, r1, r2, hr))

def code.labels.eq(c: Sh.Code, +ids: Sh.Ids, +n: U32, +m: U32, +j: U32, +t: Tt.Tail, +rest: List<&2, Sx.Block>) ->
  {Labels(Tt.Code.blocks(c, ids, n, m, j, t, rest)) == Code.labels(c, n, j, Labels(rest)) : List<&2, U32>}:
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{_, e, d}:
      code.labels.eq(d, ids, Tt.Exp.next(e, n), m, j, t, rest)
    case Sh.Code.put{_, i, e, d}:
      code.labels.eq(d, ids, U32.inc(Tt.Exp.next(e, Tt.Exp.next(i, n))), m, j, t, rest)
    case Sh.Code.if{e, +a, +b, +d}:
      +l = Tt.Exp.next(e, n)
      +na = U32.add(l, 4)
      +nb = Tt.Code.next(a, na)
      +nd = Tt.Code.next(b, nb)
      +ta = Tt.Code.body(a, ids, na, Tt.Tail.goto(l))
      +tb = Tt.Code.body(b, ids, nb, Tt.Tail.goto(l))
      +td = Tt.Code.body(d, ids, nd, t)
      +r3 : List<&2, Sx.Block> = Con{Tt.Tail.block(l, td), Tt.Code.blocks(d, ids, nd, m, j, t, rest)}
      +r2 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(l, 2), tb), Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), r3)}
      +hd : {Labels(r3) == Con{l, Code.labels(d, nd, j, Labels(rest))} : List<&2, U32>} =
        con.eq(C.Label(Tt.Tail.block(l, td)), l, Labels(Tt.Code.blocks(d, ids, nd, m, j, t, rest)), Code.labels(d, nd, j, Labels(rest)),
          label.block(l, td), code.labels.eq(d, ids, nd, m, j, t, rest))
      +hb : {Labels(r2) == Con{U32.add(l, 2), Code.labels(b, nb, j, Con{l, Code.labels(d, nd, j, Labels(rest))})} : List<&2, U32>} =
        con.eq(C.Label(Tt.Tail.block(U32.add(l, 2), tb)), U32.add(l, 2), Labels(Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), r3)),
          Code.labels(b, nb, j, Con{l, Code.labels(d, nd, j, Labels(rest))}),
          label.block(U32.add(l, 2), tb),
          Equal.trans(List<&2, U32>, Labels(Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), r3)), Code.labels(b, nb, j, Labels(r3)),
            Code.labels(b, nb, j, Con{l, Code.labels(d, nd, j, Labels(rest))}),
            code.labels.eq(b, ids, nb, m, j, Tt.Tail.goto(l), r3),
            Equal.cong(List<&2, U32>, List<&2, U32>, r => Code.labels(b, nb, j, r), Labels(r3), Con{l, Code.labels(d, nd, j, Labels(rest))}, hd)))
      con.eq(C.Label(Tt.Tail.block(U32.add(l, 1), ta)), U32.add(l, 1), Labels(Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), r2)),
        Code.labels(a, na, j, Con{U32.add(l, 2), Code.labels(b, nb, j, Con{l, Code.labels(d, nd, j, Labels(rest))})}),
        label.block(U32.add(l, 1), ta),
        Equal.trans(List<&2, U32>, Labels(Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), r2)), Code.labels(a, na, j, Labels(r2)),
          Code.labels(a, na, j, Con{U32.add(l, 2), Code.labels(b, nb, j, Con{l, Code.labels(d, nd, j, Labels(rest))})}),
          code.labels.eq(a, ids, na, m, j, Tt.Tail.goto(l), r2),
          Equal.cong(List<&2, U32>, List<&2, U32>, r => Code.labels(a, na, j, r), Labels(r2), Con{U32.add(l, 2), Code.labels(b, nb, j, Con{l, Code.labels(d, nd, j, Labels(rest))})}, hb)))
    case Sh.Code.switch{e, +cs, +d}:
      +l = Tt.Exp.next(e, n)
      +na = Tt.Cases.count(cs, U32.inc(l))
      +nd = Tt.Code.next(cs, na)
      +td = Tt.Code.body(d, ids, nd, t)
      +r3 : List<&2, Sx.Block> = Con{Tt.Tail.block(l, td), Tt.Code.blocks(d, ids, nd, m, j, t, rest)}
      +hd : {Labels(r3) == Con{l, Code.labels(d, nd, j, Labels(rest))} : List<&2, U32>} =
        con.eq(C.Label(Tt.Tail.block(l, td)), l, Labels(Tt.Code.blocks(d, ids, nd, m, j, t, rest)), Code.labels(d, nd, j, Labels(rest)),
          label.block(l, td), code.labels.eq(d, ids, nd, m, j, t, rest))
      Equal.trans(List<&2, U32>, Labels(Tt.Code.blocks(cs, ids, na, l, l, t, r3)), Code.labels(cs, na, l, Labels(r3)),
        Code.labels(cs, na, l, Con{l, Code.labels(d, nd, j, Labels(rest))}),
        code.labels.eq(cs, ids, na, l, l, t, r3),
        Equal.cong(List<&2, U32>, List<&2, U32>, r => Code.labels(cs, na, l, r), Labels(r3), Con{l, Code.labels(d, nd, j, Labels(rest))}, hd))
    case Sh.Code.case{+a, +cs}:
      +nc = Tt.Code.next(a, n)
      +ta = Tt.Code.body(a, ids, n, Tt.Tail.goto(m))
      +rc = Tt.Code.blocks(cs, ids, nc, m, U32.inc(j), t, rest)
      con.eq(C.Label(Tt.Tail.block(U32.inc(j), ta)), U32.inc(j), Labels(Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), rc)),
        Code.labels(a, n, j, Code.labels(cs, nc, U32.inc(j), Labels(rest))),
        label.block(U32.inc(j), ta),
        Equal.trans(List<&2, U32>, Labels(Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), rc)), Code.labels(a, n, j, Labels(rc)),
          Code.labels(a, n, j, Code.labels(cs, nc, U32.inc(j), Labels(rest))),
          code.labels.eq(a, ids, n, m, j, Tt.Tail.goto(m), rc),
          Equal.cong(List<&2, U32>, List<&2, U32>, r => Code.labels(a, n, j, r), Labels(rc), Code.labels(cs, nc, U32.inc(j), Labels(rest)),
            code.labels.eq(cs, ids, nc, m, U32.inc(j), t, rest))))

def Shader.labels(s: Sh.Shader, +l: U32) -> List<&2, U32>:
  match s:
    case Sh.Shader{_, +a, +t, +b, +c}:
      +na = U32.inc(l)
      +h = Tt.Code.next(a, na)
      +nb = U32.inc(Tt.Exp.next(t, U32.add(h, 4)))
      +nc = Tt.Code.next(b, nb)
      Con{l, Code.labels(a, na, 0, Con{h, Con{U32.add(h, 1), Code.labels(b, nb, 0, Con{U32.add(h, 2), Con{U32.add(h, 3), Code.labels(c, nc, 0, Nil{})}})}})}

def shader.labels.eq(s: Sh.Shader, +ids: Sh.Ids, +l: U32) -> {Labels(Tt.Shader.blocks(s, ids, l)) == Shader.labels(s, l) : List<&2, U32>}:
  match s:
    case Sh.Shader{+vars, +a, +t, +b, +c}:
      +na = U32.inc(l)
      +h = Tt.Code.next(a, na)
      +nb = U32.inc(Tt.Exp.next(t, U32.add(h, 4)))
      +nc = Tt.Code.next(b, nb)
      +t0 = Tt.Tail.start(vars, ids, Tt.Code.body(a, ids, na, Tt.Tail.goto(h)))
      +tb = Tt.Code.body(b, ids, nb, Tt.Tail.goto(U32.add(h, 2)))
      +tc = Tt.Code.body(c, ids, nc, Tt.Tail.leave())
      +r3 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(h, 3), tc), Tt.Code.blocks(c, ids, nc, 0, 0, Tt.Tail.leave(), Nil{})}
      +r2 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(h, 2), Tt.Tail.goto(h)), r3}
      +r1 : List<&2, Sx.Block> = Con{Tt.Loop.head(t, ids, h), Con{Tt.Tail.block(U32.add(h, 1), tb), Tt.Code.blocks(b, ids, nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), r2)}}
      +hc : {Labels(r3) == Con{U32.add(h, 3), Code.labels(c, nc, 0, Nil{})} : List<&2, U32>} =
        con.eq(C.Label(Tt.Tail.block(U32.add(h, 3), tc)), U32.add(h, 3), Labels(Tt.Code.blocks(c, ids, nc, 0, 0, Tt.Tail.leave(), Nil{})), Code.labels(c, nc, 0, Nil{}),
          label.block(U32.add(h, 3), tc), code.labels.eq(c, ids, nc, 0, 0, Tt.Tail.leave(), Nil{}))
      +h2 : {Labels(r2) == Con{U32.add(h, 2), Con{U32.add(h, 3), Code.labels(c, nc, 0, Nil{})}} : List<&2, U32>} =
        Equal.cong(List<&2, U32>, List<&2, U32>, r => Con{U32.add(h, 2), r}, Labels(r3), Con{U32.add(h, 3), Code.labels(c, nc, 0, Nil{})}, hc)
      +hb : {Labels(r1) == Con{h, Con{U32.add(h, 1), Code.labels(b, nb, 0, Con{U32.add(h, 2), Con{U32.add(h, 3), Code.labels(c, nc, 0, Nil{})}})}} : List<&2, U32>} =
        Equal.cong(List<&2, U32>, List<&2, U32>, r => Con{h, r},
          Con{C.Label(Tt.Tail.block(U32.add(h, 1), tb)), Labels(Tt.Code.blocks(b, ids, nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), r2))},
          Con{U32.add(h, 1), Code.labels(b, nb, 0, Con{U32.add(h, 2), Con{U32.add(h, 3), Code.labels(c, nc, 0, Nil{})}})},
          con.eq(C.Label(Tt.Tail.block(U32.add(h, 1), tb)), U32.add(h, 1),
            Labels(Tt.Code.blocks(b, ids, nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), r2)),
            Code.labels(b, nb, 0, Con{U32.add(h, 2), Con{U32.add(h, 3), Code.labels(c, nc, 0, Nil{})}}),
            label.block(U32.add(h, 1), tb),
            Equal.trans(List<&2, U32>, Labels(Tt.Code.blocks(b, ids, nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), r2)), Code.labels(b, nb, 0, Labels(r2)),
              Code.labels(b, nb, 0, Con{U32.add(h, 2), Con{U32.add(h, 3), Code.labels(c, nc, 0, Nil{})}}),
              code.labels.eq(b, ids, nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), r2),
              Equal.cong(List<&2, U32>, List<&2, U32>, r => Code.labels(b, nb, 0, r), Labels(r2), Con{U32.add(h, 2), Con{U32.add(h, 3), Code.labels(c, nc, 0, Nil{})}}, h2))))
      con.eq(C.Label(Tt.Tail.block(l, t0)), l, Labels(Tt.Code.blocks(a, ids, na, 0, 0, Tt.Tail.goto(h), r1)),
        Code.labels(a, na, 0, Con{h, Con{U32.add(h, 1), Code.labels(b, nb, 0, Con{U32.add(h, 2), Con{U32.add(h, 3), Code.labels(c, nc, 0, Nil{})}})}}),
        label.block(l, t0),
        Equal.trans(List<&2, U32>, Labels(Tt.Code.blocks(a, ids, na, 0, 0, Tt.Tail.goto(h), r1)), Code.labels(a, na, 0, Labels(r1)),
          Code.labels(a, na, 0, Con{h, Con{U32.add(h, 1), Code.labels(b, nb, 0, Con{U32.add(h, 2), Con{U32.add(h, 3), Code.labels(c, nc, 0, Nil{})}})}}),
          code.labels.eq(a, ids, na, 0, 0, Tt.Tail.goto(h), r1),
          Equal.cong(List<&2, U32>, List<&2, U32>, r => Code.labels(a, na, 0, r), Labels(r1),
            Con{h, Con{U32.add(h, 1), Code.labels(b, nb, 0, Con{U32.add(h, 2), Con{U32.add(h, 3), Code.labels(c, nc, 0, Nil{})}})}}, hb)))

def units.none() -> {Units(Tr.Tree.none{}) == Tr.Tree.none{} : Tr.Tree<Unit>}:
  {==}

def fresh.of(+s: Sh.Shader, +ids: Sh.Ids, +l: U32, +l0: U32, el: {l == l0 : U32}, h: Yes(Fresh.u(Shader.labels(s, l0), Tr.Tree.none{}))) -> Yes(La.Fresh(Tt.Shader.blocks(s, ids, l), Tr.Tree.none{})):
  Equal.trans(Bool, La.Fresh(Tt.Shader.blocks(s, ids, l), Tr.Tree.none{}), Fresh.u(Labels(Tt.Shader.blocks(s, ids, l)), Units(Tr.Tree.none{})), True{},
    fresh.eq(Tt.Shader.blocks(s, ids, l), Tr.Tree.none{}),
    Equal.trans(Bool, Fresh.u(Labels(Tt.Shader.blocks(s, ids, l)), Units(Tr.Tree.none{})), Fresh.u(Labels(Tt.Shader.blocks(s, ids, l)), Tr.Tree.none{}), True{},
      Equal.cong(Tr.Tree<Unit>, Bool, u => Fresh.u(Labels(Tt.Shader.blocks(s, ids, l)), u), Units(Tr.Tree.none{}), Tr.Tree.none{}, units.none()),
      Equal.trans(Bool, Fresh.u(Labels(Tt.Shader.blocks(s, ids, l)), Tr.Tree.none{}), Fresh.u(Shader.labels(s, l), Tr.Tree.none{}), True{},
        Equal.cong(List<&2, U32>, Bool, ls => Fresh.u(ls, Tr.Tree.none{}), Labels(Tt.Shader.blocks(s, ids, l)), Shader.labels(s, l), shader.labels.eq(s, ids, l)),
        Equal.trans(Bool, Fresh.u(Shader.labels(s, l), Tr.Tree.none{}), Fresh.u(Shader.labels(s, l0), Tr.Tree.none{}), True{},
          Equal.cong(U32, Bool, x => Fresh.u(Shader.labels(s, x), Tr.Tree.none{}), l, l0, el), h))))

def fresh.closed() -> Yes(Fresh.u(Shader.labels(Ma.Machine.shader(), 120), Tr.Tree.none{})):
  {==}

# the labels are new
def fresh() -> Yes(La.Fresh(Tt.Shader.blocks(Ma.Machine.shader(), Ids(), Label()), Tr.Tree.none{})):
  fresh.of(Ma.Machine.shader(), Ids(), Label(), 120, label.is(), fresh.closed())
