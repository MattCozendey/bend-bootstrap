import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../../Spirv/shared/value.bend as Vl
import ../../../../Spirv/shared/lane.bend as Ln
import ../../../../Spirv/shared/proofs/order.bend as Od
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/tree.bend as Tt
import ../../Shader/proofs/steps.bend as Sp
import ../../Shader/proofs/facts.bend as F
import ../../Shader/proofs/env.bend as E
import ../../Shader/proofs/jump.bend as J
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/loop.bend as Lo
import ../../Shader/proofs/shader.bend as S
import ../impl.bend as Ma
import ./ks.bend as Ks
import ./checks.bend as Ck
import ./start.bend as St
import ./asks.bend as As
import ./turn.bend as Tn

# The lanes of the machine but the lane 0 only end
# ================================================

def steps.add(a: Nat, +b: Nat, +c: Ln.Code, +l: Ln.Lane) -> {As.Steps(Nat.add(a, b), c, l) == As.Steps(b, c, As.Steps(a, c, l)) : Ln.Lane}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      steps.add(p, b, c, As.Next(c, l))

def same.add(a: Nat, +b: Nat, +c: Ln.Code, +l: Ln.Lane, ha: As.Same(a, c, l), hb: As.Same(b, c, As.Steps(a, c, l))) -> As.Same(Nat.add(a, b), c, l):
  match a ha:
    case 0n _:
      hb
    case 1n+p Tuple{x, y}:
      (x, same.add(p, b, c, As.Next(c, l), y, hb))

def steps.three(+c: Ln.Code, +l0: Ln.Lane, +l1: Ln.Lane, +l2: Ln.Lane, +l3: Ln.Lane,
  h1: {As.Steps(28n, c, l0) == l1 : Ln.Lane},
  h2: {As.Steps(28n, c, l1) == l2 : Ln.Lane},
  h3: {As.Steps(3n, c, l2) == l3 : Ln.Lane}) ->
  {As.Steps(59n, c, l0) == l3 : Ln.Lane}:
  Equal.trans(Ln.Lane, As.Steps(59n, c, l0), As.Steps(31n, c, As.Steps(28n, c, l0)), l3,
    steps.add(28n, 31n, c, l0),
    Equal.trans(Ln.Lane, As.Steps(31n, c, As.Steps(28n, c, l0)), As.Steps(31n, c, l1), l3,
      Equal.cong(Ln.Lane, Ln.Lane, x => As.Steps(31n, c, x), As.Steps(28n, c, l0), l1, h1),
      Equal.trans(Ln.Lane, As.Steps(31n, c, l1), As.Steps(3n, c, As.Steps(28n, c, l1)), l3,
        steps.add(28n, 3n, c, l1),
        Equal.trans(Ln.Lane, As.Steps(3n, c, As.Steps(28n, c, l1)), As.Steps(3n, c, l2), l3,
          Equal.cong(Ln.Lane, Ln.Lane, x => As.Steps(3n, c, x), As.Steps(28n, c, l1), l2, h2),
          h3))))

def same.eq(+j: Nat, +c: Ln.Code, +l: Ln.Lane, +m: Ln.Lane, e: {l == m : Ln.Lane}, h: As.Same(j, c, m)) -> As.Same(j, c, l):
  %Equal.sym(Ln.Lane, l, m, e) : As.Same(j, c, _)
  h

def same.three(+c: Ln.Code, +l0: Ln.Lane, +l1: Ln.Lane, +l2: Ln.Lane,
  s1: As.Same(28n, c, l0),
  h1: {As.Steps(28n, c, l0) == l1 : Ln.Lane},
  s2: As.Same(28n, c, l1),
  h2: {As.Steps(28n, c, l1) == l2 : Ln.Lane},
  s3: As.Same(3n, c, l2)) ->
  As.Same(59n, c, l0):
  same.add(28n, 31n, c, l0, s1,
    same.eq(31n, c, As.Steps(28n, c, l0), l1, h1,
      same.add(28n, 3n, c, l1, s2,
        same.eq(3n, c, As.Steps(28n, c, l1), l2, h2, s3))))

def steps.code(+j: Nat, +c1: Ln.Code, +c2: Ln.Code, +l: Ln.Lane, +m: Ln.Lane, ec: {c1 == c2 : Ln.Code}, h: {As.Steps(j, c1, l) == m : Ln.Lane}) ->
  {As.Steps(j, c2, l) == m : Ln.Lane}:
  %ec : {As.Steps(j, _, l) == m : Ln.Lane}
  h

def same.code(+j: Nat, +c1: Ln.Code, +c2: Ln.Code, +l: Ln.Lane, ec: {c1 == c2 : Ln.Code}, h: As.Same(j, c1, l)) ->
  As.Same(j, c2, l):
  %ec : As.Same(j, _, l)
  h

def next.of(+c: Ln.Code, +l: Ln.Lane, +m: Ln.Lane,
  e: {Ln.Lane.step(l, c, As.Bare()) == Some{Ln.Stepped{Some{m}, As.Bare()}} : Maybe<&2, Ln.Stepped>}) -> {As.Next(c, l) == m : Ln.Lane}:
  Equal.cong(Maybe<&2, Ln.Stepped>, Ln.Lane, s => As.Step(s, l), Ln.Lane.step(l, c, As.Bare()), Some{Ln.Stepped{Some{m}, As.Bare()}}, e)

def step.same(+c: Ln.Code, +l: Ln.Lane, +m: Ln.Lane, +bs: Mm.Buffers,
  en: {As.Next(c, l) == m : Ln.Lane},
  hb: {Ln.Lane.step(l, c, bs) == Some{Ln.Stepped{Some{m}, bs}} : Maybe<&2, Ln.Stepped>}) ->
  {Ln.Lane.step(l, c, bs) == Some{Ln.Stepped{Some{As.Next(c, l)}, bs}} : Maybe<&2, Ln.Stepped>}:
  Equal.trans(Maybe<&2, Ln.Stepped>, Ln.Lane.step(l, c, bs), Some{Ln.Stepped{Some{m}, bs}}, Some{Ln.Stepped{Some{As.Next(c, l)}, bs}},
    hb, Equal.cong(Ln.Lane, Maybe<&2, Ln.Stepped>, x => Some{Ln.Stepped{Some{x}, bs}}, m, As.Next(c, l), Equal.sym(Ln.Lane, As.Next(c, l), m, en)))

def steps.make(k: Nat, +me: Mm.Self, +c: Ln.Code, +id: U32, +nx: U32, +vals: F.Vals(), +vt: F.Vals(), +b: U32, +rest: List<&2, Sx.Ins>, +end: Sx.Term, +p: Nat) ->
  {As.Steps(k, c, Ln.Lane{me, vals, Ln.Vars{vt, nx}, Nil{}, b, Tt.Vars.make(k, id, rest), end, None{}, Nat.add(k, p)}) ==
    Ln.Lane{me, S.Made.vals(k, id, nx, vals), Ln.Vars{S.Made.vt(k, nx, vt), S.Made.nx(k, nx)}, Nil{}, b, rest, end, None{}, p} : Ln.Lane}:
  match k:
    case 0n:
      {==}
    case 1n+q:
      steps.make(q, me, c, U32.inc(id), U32.inc(nx), Tr.Tree.set(Sx.Val, vals, id, Sp.Var(nx, Tt.Ty.word())), Tr.Tree.set(Sx.Val, vt, nx, Ln.Ty.blank(Tt.Ty.to_var())), b, rest, end, p)

def same.make(k: Nat, +me: Mm.Self, +c: Ln.Code, +id: U32, +nx: U32, +vals: F.Vals(), +vt: F.Vals(), +b: U32, +rest: List<&2, Sx.Ins>, +end: Sx.Term, +p: Nat) ->
  As.Same(k, c, Ln.Lane{me, vals, Ln.Vars{vt, nx}, Nil{}, b, Tt.Vars.make(k, id, rest), end, None{}, Nat.add(k, p)}):
  match k:
    case 0n:
      Unit{}
    case 1n+q:
      (+bs => {==}, same.make(q, me, c, U32.inc(id), U32.inc(nx), Tr.Tree.set(Sx.Val, vals, id, Sp.Var(nx, Tt.Ty.word())), Tr.Tree.set(Sx.Val, vt, nx, Ln.Ty.blank(Tt.Ty.to_var())), b, rest, end, p))

def steps.clear(ss: List<&2, U32>, +f: F.Fix, +id: U32, +zero: U32, +vals: F.Vals(), +vt: F.Vals(), +b: U32, +rest: List<&2, Sx.Ins>, +end: Sx.Term, +p: Nat,
  +z: F.Has(f, vals, zero, Sp.Lit(0)), h: S.Ready(ss, id, f, vals, vt)) ->
  {As.Steps(S.Count(ss), F.Fix.c(f), F.Lane.at(f, vals, vt, b, Tt.Vars.clear(S.Count(ss), id, zero, rest), end, Nat.add(S.Count(ss), p))) ==
    F.Lane.at(f, vals, S.Cleared(ss, vt), b, rest, end, p) : Ln.Lane}:
  match ss h:
    case Nil{} _:
      {==}
    case Con{+s, +more} Tuple{+a, (+o, h2)}:
      +vt2 = Tr.Tree.set(Sx.Val, vt, s, Sp.Lit(0))
      +code = Tt.Vars.clear(S.Count(more), U32.inc(id), zero, rest)
      +left = Nat.add(S.Count(more), p)
      +l0 = F.Lane.at(f, vals, vt, b, Con{Sx.Ins.store{id, zero, False{}}, code}, end, 1n+left)
      +l1 = F.Lane.at(f, vals, vt2, b, code, end, left)
      +en = next.of(F.Fix.c(f), l0, l1, Sp.store.var(id, zero, s, Tt.Ty.word(), Ln.Ty.blank(Tt.Ty.to_var()), Sp.Lit(0), F.Lane.at(f, vals, vt, b, code, end, left), F.Fix.c(f), As.Bare(), a, z, o))
      Equal.trans(Ln.Lane, As.Steps(S.Count(more), F.Fix.c(f), As.Next(F.Fix.c(f), l0)), As.Steps(S.Count(more), F.Fix.c(f), l1), F.Lane.at(f, vals, S.Cleared(more, vt2), b, rest, end, p),
        Equal.cong(Ln.Lane, Ln.Lane, x => As.Steps(S.Count(more), F.Fix.c(f), x), As.Next(F.Fix.c(f), l0), l1, en),
        steps.clear(more, f, U32.inc(id), zero, vals, vt2, b, rest, end, p, z, h2))

def same.clear(ss: List<&2, U32>, +f: F.Fix, +id: U32, +zero: U32, +vals: F.Vals(), +vt: F.Vals(), +b: U32, +rest: List<&2, Sx.Ins>, +end: Sx.Term, +p: Nat,
  +z: F.Has(f, vals, zero, Sp.Lit(0)), h: S.Ready(ss, id, f, vals, vt)) ->
  As.Same(S.Count(ss), F.Fix.c(f), F.Lane.at(f, vals, vt, b, Tt.Vars.clear(S.Count(ss), id, zero, rest), end, Nat.add(S.Count(ss), p))):
  match ss h:
    case Nil{} _:
      Unit{}
    case Con{+s, +more} Tuple{+a, (+o, h2)}:
      +vt2 = Tr.Tree.set(Sx.Val, vt, s, Sp.Lit(0))
      +code = Tt.Vars.clear(S.Count(more), U32.inc(id), zero, rest)
      +left = Nat.add(S.Count(more), p)
      +l0 = F.Lane.at(f, vals, vt, b, Con{Sx.Ins.store{id, zero, False{}}, code}, end, 1n+left)
      +l1 = F.Lane.at(f, vals, vt2, b, code, end, left)
      +en = next.of(F.Fix.c(f), l0, l1, Sp.store.var(id, zero, s, Tt.Ty.word(), Ln.Ty.blank(Tt.Ty.to_var()), Sp.Lit(0), F.Lane.at(f, vals, vt, b, code, end, left), F.Fix.c(f), As.Bare(), a, z, o))
      (+bs => step.same(F.Fix.c(f), l0, l1, bs, en, Sp.store.var(id, zero, s, Tt.Ty.word(), Ln.Ty.blank(Tt.Ty.to_var()), Sp.Lit(0), F.Lane.at(f, vals, vt, b, code, end, left), F.Fix.c(f), bs, a, z, o)),
        same.eq(S.Count(more), F.Fix.c(f), As.Next(F.Fix.c(f), l0), l1, en, same.clear(more, f, U32.inc(id), zero, vals, vt2, b, rest, end, p, z, h2)))

def steps.clear.n(+ss: List<&2, U32>, +j: Nat, e: {S.Count(ss) == j : Nat}, +f: F.Fix, +id: U32, +zero: U32, +vals: F.Vals(), +vt: F.Vals(), +b: U32, +rest: List<&2, Sx.Ins>, +end: Sx.Term, +p: Nat,
  +z: F.Has(f, vals, zero, Sp.Lit(0)), h: S.Ready(ss, id, f, vals, vt)) ->
  {As.Steps(j, F.Fix.c(f), F.Lane.at(f, vals, vt, b, Tt.Vars.clear(j, id, zero, rest), end, Nat.add(j, p))) ==
    F.Lane.at(f, vals, S.Cleared(ss, vt), b, rest, end, p) : Ln.Lane}:
  %e : {As.Steps(_, F.Fix.c(f), F.Lane.at(f, vals, vt, b, Tt.Vars.clear(_, id, zero, rest), end, Nat.add(_, p))) == F.Lane.at(f, vals, S.Cleared(ss, vt), b, rest, end, p) : Ln.Lane}
  steps.clear(ss, f, id, zero, vals, vt, b, rest, end, p, z, h)

def same.clear.n(+ss: List<&2, U32>, +j: Nat, e: {S.Count(ss) == j : Nat}, +f: F.Fix, +id: U32, +zero: U32, +vals: F.Vals(), +vt: F.Vals(), +b: U32, +rest: List<&2, Sx.Ins>, +end: Sx.Term, +p: Nat,
  +z: F.Has(f, vals, zero, Sp.Lit(0)), h: S.Ready(ss, id, f, vals, vt)) ->
  As.Same(j, F.Fix.c(f), F.Lane.at(f, vals, vt, b, Tt.Vars.clear(j, id, zero, rest), end, Nat.add(j, p))):
  %e : As.Same(_, F.Fix.c(f), F.Lane.at(f, vals, vt, b, Tt.Vars.clear(_, id, zero, rest), end, Nat.add(_, p)))
  same.clear(ss, f, id, zero, vals, vt, b, rest, end, p, z, h)

def Tail.code(+ids: Sh.Ids, +l: U32) -> List<&2, Sx.Ins>:
  +l1 = U32.inc(l)
  +l2 = U32.inc(l1)
  +l3 = U32.inc(l2)
  [Sx.Ins.load{l1, Tt.Ty.three(), 12, False{}},
   Sx.Ins.pure{l2, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [l1], [0]},
   Tt.Test.ins(l2, ids, U32.add(l3, 3))]

def Tail.end(+l: U32) -> Sx.Term:
  +l3 = U32.inc(U32.inc(U32.inc(l)))
  Sx.Term.cond{U32.add(l3, 3), U32.add(l3, 1), U32.add(l3, 2)}

def Tail.vals(+vals: F.Vals(), +l: U32, +n: U32, +more: List<&2, Sx.Val>) -> F.Vals():
  +l1 = U32.inc(l)
  +l2 = U32.inc(l1)
  +lc = U32.add(U32.inc(l2), 3)
  Tr.Tree.set(Sx.Val, Tr.Tree.set(Sx.Val, Tr.Tree.set(Sx.Val, vals, l1, St.Number(n, more)), l2, Sp.Lit(n)), lc, Sx.Val.bool{As.Other(n)})

def steps.tail(+f: F.Fix, +vals: F.Vals(), +vt: F.Vals(), +b: U32, +ids: Sh.Ids, +n: U32, +more: List<&2, Sx.Val>, +p: Nat,
  +hi: F.Has(f, vals, 12, Sp.Var(12, Tt.Ty.three())),
  +hn: {Tr.Tree.get(Sx.Val, vt, 12) == Some{St.Number(n, more)} : Maybe<&2, Sx.Val>},
  +hz: F.Has(f, vals, Sh.Ids.const(ids, 0), Sp.Lit(0)),
  +e1: {U32.is_eq(Sh.Ids.const(ids, 0), U32.inc(b)) == False{} : Bool},
  +e2: {U32.is_eq(Sh.Ids.const(ids, 0), U32.inc(U32.inc(b))) == False{} : Bool}) ->
  {As.Steps(3n, F.Fix.c(f), F.Lane.at(f, vals, vt, b, Tail.code(ids, b), Tail.end(b), 3n+p)) ==
    F.Lane.at(f, Tail.vals(vals, b, n, more), vt, b, Nil{}, Tail.end(b), p) : Ln.Lane}:
  +l1 = U32.inc(b)
  +l2 = U32.inc(l1)
  +l3 = U32.inc(l2)
  +lc = U32.add(l3, 3)
  +z0 = Sh.Ids.const(ids, 0)
  +i2 : Sx.Ins = Sx.Ins.pure{l2, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [l1], [0]}
  +i3 = Tt.Test.ins(l2, ids, lc)
  +end = Tail.end(b)
  +v1 = Tr.Tree.set(Sx.Val, vals, l1, St.Number(n, more))
  +v2 = Tr.Tree.set(Sx.Val, v1, l2, Sp.Lit(n))
  +v3 = Tr.Tree.set(Sx.Val, v2, lc, Sx.Val.bool{As.Other(n)})
  +s0 = F.Lane.at(f, vals, vt, b, Tail.code(ids, b), end, 3n+p)
  +s1 = F.Lane.at(f, v1, vt, b, [i2, i3], end, 2n+p)
  +s2 = F.Lane.at(f, v2, vt, b, [i3], end, 1n+p)
  +s3 = F.Lane.at(f, v3, vt, b, Nil{}, end, p)
  +en0 = next.of(F.Fix.c(f), s0, s1, Sp.load.var(l1, Tt.Ty.three(), 12, 12, Tt.Ty.three(), St.Number(n, more), F.Lane.at(f, vals, vt, b, [i2, i3], end, 2n+p), F.Fix.c(f), As.Bare(), hi, hn))
  +en1 = next.of(F.Fix.c(f), s1, s2, Sp.pure(l2, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [l1], [0], F.Lane.at(f, v1, vt, b, [i3], end, 1n+p), F.Fix.c(f), As.Bare(), [St.Number(n, more)], Sp.Lit(n),
    Sp.values.one(F.Lane.at(f, v1, vt, b, [i3], end, 1n+p), F.Fix.c(f), l1, St.Number(n, more), F.has.new(f, vals, l1, St.Number(n, more))), {==}))
  +hz2 = F.keep(f, v1, l2, Sp.Lit(n), z0, Sp.Lit(0), F.keep(f, vals, l1, St.Number(n, more), z0, Sp.Lit(0), hz, e1), e2)
  +en2 = next.of(F.Fix.c(f), s2, s3, Sp.pure(lc, Tt.Ty.bool(), Sx.Opc.INotEqual{}, [l2, z0], Nil{}, F.Lane.at(f, v2, vt, b, Nil{}, end, p), F.Fix.c(f), As.Bare(), [Sp.Lit(n), Sp.Lit(0)], Sx.Val.bool{As.Other(n)},
    Sp.values.two(F.Lane.at(f, v2, vt, b, Nil{}, end, p), F.Fix.c(f), l2, z0, Sp.Lit(n), Sp.Lit(0), F.has.new(f, v1, l2, Sp.Lit(n)), hz2), {==}))
  Equal.trans(Ln.Lane, As.Steps(2n, F.Fix.c(f), As.Next(F.Fix.c(f), s0)), As.Steps(2n, F.Fix.c(f), s1), s3,
    Equal.cong(Ln.Lane, Ln.Lane, x => As.Steps(2n, F.Fix.c(f), x), As.Next(F.Fix.c(f), s0), s1, en0),
    Equal.trans(Ln.Lane, As.Steps(1n, F.Fix.c(f), As.Next(F.Fix.c(f), s1)), As.Steps(1n, F.Fix.c(f), s2), s3,
      Equal.cong(Ln.Lane, Ln.Lane, x => As.Steps(1n, F.Fix.c(f), x), As.Next(F.Fix.c(f), s1), s2, en1),
      en2))

def same.tail(+f: F.Fix, +vals: F.Vals(), +vt: F.Vals(), +b: U32, +ids: Sh.Ids, +n: U32, +more: List<&2, Sx.Val>, +p: Nat,
  +hi: F.Has(f, vals, 12, Sp.Var(12, Tt.Ty.three())),
  +hn: {Tr.Tree.get(Sx.Val, vt, 12) == Some{St.Number(n, more)} : Maybe<&2, Sx.Val>},
  +hz: F.Has(f, vals, Sh.Ids.const(ids, 0), Sp.Lit(0)),
  +e1: {U32.is_eq(Sh.Ids.const(ids, 0), U32.inc(b)) == False{} : Bool},
  +e2: {U32.is_eq(Sh.Ids.const(ids, 0), U32.inc(U32.inc(b))) == False{} : Bool}) ->
  As.Same(3n, F.Fix.c(f), F.Lane.at(f, vals, vt, b, Tail.code(ids, b), Tail.end(b), 3n+p)):
  +l1 = U32.inc(b)
  +l2 = U32.inc(l1)
  +l3 = U32.inc(l2)
  +lc = U32.add(l3, 3)
  +z0 = Sh.Ids.const(ids, 0)
  +i2 : Sx.Ins = Sx.Ins.pure{l2, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [l1], [0]}
  +i3 = Tt.Test.ins(l2, ids, lc)
  +end = Tail.end(b)
  +v1 = Tr.Tree.set(Sx.Val, vals, l1, St.Number(n, more))
  +v2 = Tr.Tree.set(Sx.Val, v1, l2, Sp.Lit(n))
  +v3 = Tr.Tree.set(Sx.Val, v2, lc, Sx.Val.bool{As.Other(n)})
  +s0 = F.Lane.at(f, vals, vt, b, Tail.code(ids, b), end, 3n+p)
  +s1 = F.Lane.at(f, v1, vt, b, [i2, i3], end, 2n+p)
  +s2 = F.Lane.at(f, v2, vt, b, [i3], end, 1n+p)
  +s3 = F.Lane.at(f, v3, vt, b, Nil{}, end, p)
  +en0 = next.of(F.Fix.c(f), s0, s1, Sp.load.var(l1, Tt.Ty.three(), 12, 12, Tt.Ty.three(), St.Number(n, more), F.Lane.at(f, vals, vt, b, [i2, i3], end, 2n+p), F.Fix.c(f), As.Bare(), hi, hn))
  +en1 = next.of(F.Fix.c(f), s1, s2, Sp.pure(l2, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [l1], [0], F.Lane.at(f, v1, vt, b, [i3], end, 1n+p), F.Fix.c(f), As.Bare(), [St.Number(n, more)], Sp.Lit(n),
    Sp.values.one(F.Lane.at(f, v1, vt, b, [i3], end, 1n+p), F.Fix.c(f), l1, St.Number(n, more), F.has.new(f, vals, l1, St.Number(n, more))), {==}))
  +hz2 = F.keep(f, v1, l2, Sp.Lit(n), z0, Sp.Lit(0), F.keep(f, vals, l1, St.Number(n, more), z0, Sp.Lit(0), hz, e1), e2)
  +en2 = next.of(F.Fix.c(f), s2, s3, Sp.pure(lc, Tt.Ty.bool(), Sx.Opc.INotEqual{}, [l2, z0], Nil{}, F.Lane.at(f, v2, vt, b, Nil{}, end, p), F.Fix.c(f), As.Bare(), [Sp.Lit(n), Sp.Lit(0)], Sx.Val.bool{As.Other(n)},
    Sp.values.two(F.Lane.at(f, v2, vt, b, Nil{}, end, p), F.Fix.c(f), l2, z0, Sp.Lit(n), Sp.Lit(0), F.has.new(f, v1, l2, Sp.Lit(n)), hz2), {==}))
  (+bs => step.same(F.Fix.c(f), s0, s1, bs, en0, Sp.load.var(l1, Tt.Ty.three(), 12, 12, Tt.Ty.three(), St.Number(n, more), F.Lane.at(f, vals, vt, b, [i2, i3], end, 2n+p), F.Fix.c(f), bs, hi, hn)),
    same.eq(2n, F.Fix.c(f), As.Next(F.Fix.c(f), s0), s1, en0,
      (+bs => step.same(F.Fix.c(f), s1, s2, bs, en1, Sp.pure(l2, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [l1], [0], F.Lane.at(f, v1, vt, b, [i3], end, 1n+p), F.Fix.c(f), bs, [St.Number(n, more)], Sp.Lit(n),
        Sp.values.one(F.Lane.at(f, v1, vt, b, [i3], end, 1n+p), F.Fix.c(f), l1, St.Number(n, more), F.has.new(f, vals, l1, St.Number(n, more))), {==})),
        same.eq(1n, F.Fix.c(f), As.Next(F.Fix.c(f), s1), s2, en1,
          (+bs => step.same(F.Fix.c(f), s2, s3, bs, en2, Sp.pure(lc, Tt.Ty.bool(), Sx.Opc.INotEqual{}, [l2, z0], Nil{}, F.Lane.at(f, v2, vt, b, Nil{}, end, p), F.Fix.c(f), bs, [Sp.Lit(n), Sp.Lit(0)], Sx.Val.bool{As.Other(n)},
            Sp.values.two(F.Lane.at(f, v2, vt, b, Nil{}, end, p), F.Fix.c(f), l2, z0, Sp.Lit(n), Sp.Lit(0), F.has.new(f, v1, l2, Sp.Lit(n)), hz2), {==})),
            Unit{})))))

def first.tail(+ids: Sh.Ids, +l: U32) ->
  {S.Shader.first(Ck.A(Ma.Machine.shader()), ids, l) == Tt.Tail{Tail.code(ids, l), Sx.Merge.selection{U32.inc(U32.inc(U32.inc(l)))}, Tail.end(l)} : Tt.Tail}:
  {==}

def head.open(-u: Unit) -> {As.Head() == Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label())) : Tt.Tail}:
  {==}

def head.start(+ids: Sh.Ids, +l: U32) ->
  {Tt.Tail.start(Ma.Vars.count(), ids, Tt.Tail{Tail.code(ids, l), Sx.Merge.selection{U32.inc(U32.inc(U32.inc(l)))}, Tail.end(l)}) ==
    Tt.Tail{Tt.Vars.make(28n, Sh.Ids.var(ids, 0), Tt.Vars.clear(28n, Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), Tail.code(ids, l))), Sx.Merge.selection{U32.inc(U32.inc(U32.inc(l)))}, Tail.end(l)} : Tt.Tail}:
  {==}

def head.is(-u: Unit) ->
  {As.Head() == Tt.Tail{Tt.Vars.make(28n, Sh.Ids.var(Ck.Ids(), 0), Tt.Vars.clear(28n, Sh.Ids.var(Ck.Ids(), 0), Sh.Ids.const(Ck.Ids(), 0), Tail.code(Ck.Ids(), Ck.Label()))), Sx.Merge.selection{U32.inc(U32.inc(U32.inc(Ck.Label())))}, Tail.end(Ck.Label())} : Tt.Tail}:
  Equal.trans(Tt.Tail, As.Head(), Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label())),
    Tt.Tail{Tt.Vars.make(28n, Sh.Ids.var(Ck.Ids(), 0), Tt.Vars.clear(28n, Sh.Ids.var(Ck.Ids(), 0), Sh.Ids.const(Ck.Ids(), 0), Tail.code(Ck.Ids(), Ck.Label()))), Sx.Merge.selection{U32.inc(U32.inc(U32.inc(Ck.Label())))}, Tail.end(Ck.Label())},
    head.open(Unit{}),
    Equal.trans(Tt.Tail, Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label())),
      Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), Tt.Tail{Tail.code(Ck.Ids(), Ck.Label()), Sx.Merge.selection{U32.inc(U32.inc(U32.inc(Ck.Label())))}, Tail.end(Ck.Label())}),
      Tt.Tail{Tt.Vars.make(28n, Sh.Ids.var(Ck.Ids(), 0), Tt.Vars.clear(28n, Sh.Ids.var(Ck.Ids(), 0), Sh.Ids.const(Ck.Ids(), 0), Tail.code(Ck.Ids(), Ck.Label()))), Sx.Merge.selection{U32.inc(U32.inc(U32.inc(Ck.Label())))}, Tail.end(Ck.Label())},
      Equal.cong(Tt.Tail, Tt.Tail, t => Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), t), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label()),
        Tt.Tail{Tail.code(Ck.Ids(), Ck.Label()), Sx.Merge.selection{U32.inc(U32.inc(U32.inc(Ck.Label())))}, Tail.end(Ck.Label())}, first.tail(Ck.Ids(), Ck.Label())),
      head.start(Ck.Ids(), Ck.Label())))

def var0.is() -> {St.Var0() == 92 : U32}:
  {==}

def var0.eq(-u: Unit) -> {Sh.Ids.var(Ck.Ids(), 0) == St.Var0() : U32}:
  Equal.trans(U32, Sh.Ids.var(Ck.Ids(), 0), 92, St.Var0(),
    Equal.trans(U32, Sh.Ids.var(Ck.Ids(), 0), Sh.Ids.var(Ks.Ids0(), 0), 92,
      Equal.cong(Sh.Ids, U32, ids => Sh.Ids.var(ids, 0), Ck.Ids(), Ks.Ids0(), Ck.ids.is()),
      {==}),
    Equal.sym(U32, St.Var0(), 92, var0.is()))

def vals.num() -> {S.Made.vals(28n, 92, Ck.First(), Tr.Tree.none{}) == St.Vals() : F.Vals()}:
  {==}

def vals.open() -> {S.Made.vals(28n, St.Var0(), Ck.First(), Tr.Tree.none{}) == St.Vals() : F.Vals()}:
  Equal.trans(F.Vals(), S.Made.vals(28n, St.Var0(), Ck.First(), Tr.Tree.none{}), S.Made.vals(28n, 92, Ck.First(), Tr.Tree.none{}), St.Vals(),
    Equal.cong(U32, F.Vals(), v => S.Made.vals(28n, v, Ck.First(), Tr.Tree.none{}), St.Var0(), 92, var0.is()),
    vals.num())

def made.vt.open(+n: U32, +more: List<&2, Sx.Val>) -> {S.Made.vt(28n, Ck.First(), St.Input(n, more)) == St.Made(n, more) : F.Vals()}:
  {==}

def const.zero.is(-u: Unit) -> {Sh.Ids.const(Ck.Ids(), 0) == 18 : U32}:
  Equal.trans(U32, Sh.Ids.const(Ck.Ids(), 0), Sh.Ids.const(Ks.Ids0(), 0), 18,
    Equal.cong(Sh.Ids, U32, ids => Sh.Ids.const(ids, 0), Ck.Ids(), Ks.Ids0(), Ck.ids.is()),
    {==})

def neq.u32(+a: U32, +a0: U32, +b: U32, +b0: U32, ea: {a == a0 : U32}, eb: {b == b0 : U32}, e: {U32.is_eq(a0, b0) == False{} : Bool}) ->
  {U32.is_eq(a, b) == False{} : Bool}:
  Equal.trans(Bool, U32.is_eq(a, b), U32.is_eq(a0, b), False{},
    Equal.cong(U32, Bool, x => U32.is_eq(x, b), a, a0, ea),
    Equal.trans(Bool, U32.is_eq(a0, b), U32.is_eq(a0, b0), False{},
      Equal.cong(U32, Bool, y => U32.is_eq(a0, y), b, b0, eb), e))

def neq.one(-u: Unit) -> {U32.is_eq(Sh.Ids.const(Ck.Ids(), 0), U32.inc(Ck.Label())) == False{} : Bool}:
  neq.u32(Sh.Ids.const(Ck.Ids(), 0), 18, U32.inc(Ck.Label()), 121, const.zero.is(Unit{}),
    Equal.cong(U32, U32, l => U32.inc(l), Ck.Label(), 120, Ck.label.is()), {==})

def neq.two(-u: Unit) -> {U32.is_eq(Sh.Ids.const(Ck.Ids(), 0), U32.inc(U32.inc(Ck.Label()))) == False{} : Bool}:
  neq.u32(Sh.Ids.const(Ck.Ids(), 0), 18, U32.inc(U32.inc(Ck.Label())), 122, const.zero.is(Unit{}),
    Equal.cong(U32, U32, l => U32.inc(U32.inc(l)), Ck.Label(), 120, Ck.label.is()), {==})

def Begin.at(+n: U32, +more: List<&2, Sx.Val>, +r: Nat, +ids: Sh.Ids, +l: U32, +v0: U32) -> Ln.Lane:
  Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{St.Input(n, more), Ck.First()}, Nil{}, l,
    Tt.Vars.make(28n, v0, Tt.Vars.clear(28n, v0, Sh.Ids.const(ids, 0), Tail.code(ids, l))),
    Tail.end(l), None{}, Nat.add(28n, Nat.add(28n, 3n+Nat.add(12n, r)))}

def begin.of(+n: U32, +more: List<&2, Sx.Val>, +r: Nat, +l: U32, +t: Tt.Tail) -> Ln.Lane:
  Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{St.Input(n, more), Ck.First()}, Nil{}, l, Tt.Tail.code(t), Tt.Tail.end(t), None{}, Nat.add(71n, r)}

def begin.open(+n: U32, +more: List<&2, Sx.Val>, +r: Nat) -> {As.Begin(n, more, Nat.add(71n, r)) == begin.of(n, more, r, Ck.Label(), As.Head()) : Ln.Lane}:
  {==}

def begin.tail(+n: U32, +more: List<&2, Sx.Val>, +r: Nat, +ids: Sh.Ids, +l: U32, +v0: U32) ->
  {begin.of(n, more, r, l, Tt.Tail{Tt.Vars.make(28n, v0, Tt.Vars.clear(28n, v0, Sh.Ids.const(ids, 0), Tail.code(ids, l))), Sx.Merge.selection{U32.inc(U32.inc(U32.inc(l)))}, Tail.end(l)}) ==
    Begin.at(n, more, r, ids, l, v0) : Ln.Lane}:
  {==}

def begin.eq(+n: U32, +more: List<&2, Sx.Val>, +r: Nat) -> {As.Begin(n, more, Nat.add(71n, r)) == Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0()) : Ln.Lane}:
  +ht : Tt.Tail = Tt.Tail{Tt.Vars.make(28n, Sh.Ids.var(Ck.Ids(), 0), Tt.Vars.clear(28n, Sh.Ids.var(Ck.Ids(), 0), Sh.Ids.const(Ck.Ids(), 0), Tail.code(Ck.Ids(), Ck.Label()))), Sx.Merge.selection{U32.inc(U32.inc(U32.inc(Ck.Label())))}, Tail.end(Ck.Label())}
  Equal.trans(Ln.Lane, As.Begin(n, more, Nat.add(71n, r)), begin.of(n, more, r, Ck.Label(), As.Head()), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0()),
    begin.open(n, more, r),
    Equal.trans(Ln.Lane, begin.of(n, more, r, Ck.Label(), As.Head()), begin.of(n, more, r, Ck.Label(), ht), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0()),
      Equal.cong(Tt.Tail, Ln.Lane, t => begin.of(n, more, r, Ck.Label(), t), As.Head(), ht, head.is(Unit{})),
      Equal.trans(Ln.Lane, begin.of(n, more, r, Ck.Label(), ht), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), Sh.Ids.var(Ck.Ids(), 0)), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0()),
        begin.tail(n, more, r, Ck.Ids(), Ck.Label(), Sh.Ids.var(Ck.Ids(), 0)),
        Equal.cong(U32, Ln.Lane, v => Begin.at(n, more, r, Ck.Ids(), Ck.Label(), v), Sh.Ids.var(Ck.Ids(), 0), St.Var0(), var0.eq(Unit{})))))

def count.ss(-u: Unit) -> {S.Count(S.Made.ss(28n, Ck.First())) == 28n : Nat}:
  {==}

def fix.me.of(+c: Ln.Code, +a: U32, +ids: Sh.Ids, +n0: U32, +ss: List<&2, U32>, +nx: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) ->
  {F.Fix.me(F.Fix{c, a, 0n, Mm.Clock.new(), ids, n0, ss, nx, lane, more, t}) == Mm.Self{a, 0n, Mm.Clock.new()} : Mm.Self}:
  {==}

def fix.nx.of(+c: Ln.Code, +a: U32, +ids: Sh.Ids, +n0: U32, +ss: List<&2, U32>, +nx: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) ->
  {F.Fix.nx(F.Fix{c, a, 0n, Mm.Clock.new(), ids, n0, ss, nx, lane, more, t}) == nx : U32}:
  {==}

def fix.ids.of(+c: Ln.Code, +a: U32, +ids: Sh.Ids, +n0: U32, +ss: List<&2, U32>, +nx: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) ->
  {F.Fix.ids(F.Fix{c, a, 0n, Mm.Clock.new(), ids, n0, ss, nx, lane, more, t}) == ids : Sh.Ids}:
  {==}

def lane.made(+f: F.Fix, +me: Mm.Self, +nx: U32, +vals1: F.Vals(), +vals2: F.Vals(), +vt1: F.Vals(), +vt2: F.Vals(), +b: U32, +code: List<&2, Sx.Ins>, +end: Sx.Term, +left: Nat,
  em: {F.Fix.me(f) == me : Mm.Self}, en: {F.Fix.nx(f) == nx : U32}, ev: {vals1 == vals2 : F.Vals()}, et: {vt1 == vt2 : F.Vals()}) ->
  {Ln.Lane{me, vals1, Ln.Vars{vt1, nx}, Nil{}, b, code, end, None{}, left} == F.Lane.at(f, vals2, vt2, b, code, end, left) : Ln.Lane}:
  %em : {Ln.Lane{_, vals1, Ln.Vars{vt1, nx}, Nil{}, b, code, end, None{}, left} == F.Lane.at(f, vals2, vt2, b, code, end, left) : Ln.Lane}
  %en : {Ln.Lane{F.Fix.me(f), vals1, Ln.Vars{vt1, _}, Nil{}, b, code, end, None{}, left} == F.Lane.at(f, vals2, vt2, b, code, end, left) : Ln.Lane}
  %Equal.sym(F.Vals(), vals1, vals2, ev) : {Ln.Lane{F.Fix.me(f), _, Ln.Vars{vt1, F.Fix.nx(f)}, Nil{}, b, code, end, None{}, left} == F.Lane.at(f, vals2, vt2, b, code, end, left) : Ln.Lane}
  %Equal.sym(F.Vals(), vt1, vt2, et) : {Ln.Lane{F.Fix.me(f), vals2, Ln.Vars{_, F.Fix.nx(f)}, Nil{}, b, code, end, None{}, left} == F.Lane.at(f, vals2, vt2, b, code, end, left) : Ln.Lane}
  {==}

def made.eq(+n: U32, +more: List<&2, Sx.Val>, +b: U32, +code: List<&2, Sx.Ins>, +end: Sx.Term, +left: Nat) ->
  {Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, S.Made.vals(28n, St.Var0(), Ck.First(), Tr.Tree.none{}), Ln.Vars{S.Made.vt(28n, Ck.First(), St.Input(n, more)), S.Made.nx(28n, Ck.First())}, Nil{}, b, code, end, None{}, left} ==
    F.Lane.at(Ck.Fix(n, n, more, As.Bare()), St.Vals(), St.Made(n, more), b, code, end, left) : Ln.Lane}:
  +f = Ck.Fix(n, n, more, As.Bare())
  +fo : F.Fix = F.Fix{Ck.Code(), n, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), n, more, As.Bare()}
  +em = Equal.trans(Mm.Self, F.Fix.me(f), F.Fix.me(fo), Mm.Self{n, 0n, Mm.Clock.new()},
    Equal.cong(F.Fix, Mm.Self, x => F.Fix.me(x), f, fo, St.fix.open(n, n, more, As.Bare())),
    fix.me.of(Ck.Code(), n, Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), n, more, As.Bare()))
  +en = Equal.trans(U32, F.Fix.nx(f), F.Fix.nx(fo), S.Made.nx(28n, Ck.First()),
    Equal.cong(F.Fix, U32, x => F.Fix.nx(x), f, fo, St.fix.open(n, n, more, As.Bare())),
    fix.nx.of(Ck.Code(), n, Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), n, more, As.Bare()))
  lane.made(f, Mm.Self{n, 0n, Mm.Clock.new()}, S.Made.nx(28n, Ck.First()), S.Made.vals(28n, St.Var0(), Ck.First(), Tr.Tree.none{}), St.Vals(),
    S.Made.vt(28n, Ck.First(), St.Input(n, more)), St.Made(n, more), b, code, end, left, em, en, vals.open(), made.vt.open(n, more))

def clear.open(+n: U32, +more: List<&2, Sx.Val>) -> {S.Cleared(S.Made.ss(28n, Ck.First()), St.Made(n, more)) == St.Clear(n, more) : F.Vals()}:
  {==}

def begin.at.open(+n: U32, +more: List<&2, Sx.Val>, +r: Nat, +ids: Sh.Ids, +l: U32, +v0: U32) ->
  {Begin.at(n, more, r, ids, l, v0) ==
    Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{St.Input(n, more), Ck.First()}, Nil{}, l,
      Tt.Vars.make(28n, v0, Tt.Vars.clear(28n, v0, Sh.Ids.const(ids, 0), Tail.code(ids, l))),
      Tail.end(l), None{}, Nat.add(28n, Nat.add(28n, 3n+Nat.add(12n, r)))} : Ln.Lane}:
  {==}

def first.steps.at(+n: U32, +more: List<&2, Sx.Val>, +r: Nat) ->
  {As.Steps(59n, Ck.Code(), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0())) ==
    F.Lane.at(Ck.Fix(n, n, more, As.Bare()), Tail.vals(St.Vals(), Ck.Label(), n, more), St.Clear(n, more), Ck.Label(), Nil{}, Tail.end(Ck.Label()), Nat.add(12n, r)) : Ln.Lane}:
  +f = Ck.Fix(n, n, more, As.Bare())
  +c = F.Fix.c(f)
  +z0 = Sh.Ids.const(Ck.Ids(), 0)
  +tc = Tail.code(Ck.Ids(), Ck.Label())
  +te = Tail.end(Ck.Label())
  +clr = Tt.Vars.clear(28n, St.Var0(), z0, tc)
  +p2 : Nat = 3n+Nat.add(12n, r)
  +p1 = Nat.add(28n, p2)
  +l0 : Ln.Lane = Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{St.Input(n, more), Ck.First()}, Nil{}, Ck.Label(), Tt.Vars.make(28n, St.Var0(), clr), te, None{}, Nat.add(28n, p1)}
  +l28a : Ln.Lane = Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, S.Made.vals(28n, St.Var0(), Ck.First(), Tr.Tree.none{}), Ln.Vars{S.Made.vt(28n, Ck.First(), St.Input(n, more)), S.Made.nx(28n, Ck.First())}, Nil{}, Ck.Label(), clr, te, None{}, p1}
  +l28 = F.Lane.at(f, St.Vals(), St.Made(n, more), Ck.Label(), clr, te, p1)
  +l56a = F.Lane.at(f, St.Vals(), S.Cleared(S.Made.ss(28n, Ck.First()), St.Made(n, more)), Ck.Label(), tc, te, p2)
  +l56 = F.Lane.at(f, St.Vals(), St.Clear(n, more), Ck.Label(), tc, te, p2)
  +l59 = F.Lane.at(f, Tail.vals(St.Vals(), Ck.Label(), n, more), St.Clear(n, more), Ck.Label(), Nil{}, te, Nat.add(12n, r))
  +h28 = Equal.trans(Ln.Lane, As.Steps(28n, c, l0), l28a, l28,
    steps.make(28n, Mm.Self{n, 0n, Mm.Clock.new()}, c, St.Var0(), Ck.First(), Tr.Tree.none{}, St.Input(n, more), Ck.Label(), clr, te, p1),
    made.eq(n, more, Ck.Label(), clr, te, p1))
  +h56 = Equal.trans(Ln.Lane, As.Steps(28n, c, l28), l56a, l56,
    steps.clear.n(S.Made.ss(28n, Ck.First()), 28n, count.ss(Unit{}), f, St.Var0(), z0, St.Vals(), St.Made(n, more), Ck.Label(), tc, te, p2,
      St.zero(n, n, more, As.Bare()), St.ready(n, n, more, As.Bare())),
    Equal.cong(F.Vals(), Ln.Lane, vt => F.Lane.at(f, St.Vals(), vt, Ck.Label(), tc, te, p2), S.Cleared(S.Made.ss(28n, Ck.First()), St.Made(n, more)), St.Clear(n, more), clear.open(n, more)))
  +h59 = steps.tail(f, St.Vals(), St.Clear(n, more), Ck.Label(), Ck.Ids(), n, more, Nat.add(12n, r),
    K.p2.fst(F.Has(f, St.Vals(), 12, Sp.Var(12, Tt.Ty.three())), F.Yes(U32.is_lt(12, F.Fix.n0(f))), St.input(n, n, more, As.Bare())),
    St.number(n, more), St.zero(n, n, more, As.Bare()), neq.one(Unit{}), neq.two(Unit{}))
  Equal.trans(Ln.Lane, As.Steps(59n, Ck.Code(), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0())), As.Steps(59n, Ck.Code(), l0), l59,
    Equal.cong(Ln.Lane, Ln.Lane, x => As.Steps(59n, Ck.Code(), x), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0()), l0, begin.at.open(n, more, r, Ck.Ids(), Ck.Label(), St.Var0())),
    steps.code(59n, c, Ck.Code(), l0, l59, St.fix.c(n, n, more, As.Bare()), steps.three(c, l0, l28, l56, l59, h28, h56, h59)))

def first.steps(+n: U32, +more: List<&2, Sx.Val>, +r: Nat) ->
  {As.Steps(59n, Ck.Code(), As.Begin(n, more, Nat.add(71n, r))) ==
    F.Lane.at(Ck.Fix(n, n, more, As.Bare()), Tail.vals(St.Vals(), Ck.Label(), n, more), St.Clear(n, more), Ck.Label(), Nil{}, Tail.end(Ck.Label()), Nat.add(12n, r)) : Ln.Lane}:
  Equal.trans(Ln.Lane, As.Steps(59n, Ck.Code(), As.Begin(n, more, Nat.add(71n, r))), As.Steps(59n, Ck.Code(), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0())),
    F.Lane.at(Ck.Fix(n, n, more, As.Bare()), Tail.vals(St.Vals(), Ck.Label(), n, more), St.Clear(n, more), Ck.Label(), Nil{}, Tail.end(Ck.Label()), Nat.add(12n, r)),
    Equal.cong(Ln.Lane, Ln.Lane, l => As.Steps(59n, Ck.Code(), l), As.Begin(n, more, Nat.add(71n, r)), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0()), begin.eq(n, more, r)),
    first.steps.at(n, more, r))

def first.at(+n: U32, +more: List<&2, Sx.Val>, +r: Nat) -> As.Same(59n, Ck.Code(), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0())):
  +f = Ck.Fix(n, n, more, As.Bare())
  +c = F.Fix.c(f)
  +z0 = Sh.Ids.const(Ck.Ids(), 0)
  +tc = Tail.code(Ck.Ids(), Ck.Label())
  +te = Tail.end(Ck.Label())
  +clr = Tt.Vars.clear(28n, St.Var0(), z0, tc)
  +p2 : Nat = 3n+Nat.add(12n, r)
  +p1 = Nat.add(28n, p2)
  +l0 : Ln.Lane = Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{St.Input(n, more), Ck.First()}, Nil{}, Ck.Label(), Tt.Vars.make(28n, St.Var0(), clr), te, None{}, Nat.add(28n, p1)}
  +l28a : Ln.Lane = Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, S.Made.vals(28n, St.Var0(), Ck.First(), Tr.Tree.none{}), Ln.Vars{S.Made.vt(28n, Ck.First(), St.Input(n, more)), S.Made.nx(28n, Ck.First())}, Nil{}, Ck.Label(), clr, te, None{}, p1}
  +l28 = F.Lane.at(f, St.Vals(), St.Made(n, more), Ck.Label(), clr, te, p1)
  +l56a = F.Lane.at(f, St.Vals(), S.Cleared(S.Made.ss(28n, Ck.First()), St.Made(n, more)), Ck.Label(), tc, te, p2)
  +l56 = F.Lane.at(f, St.Vals(), St.Clear(n, more), Ck.Label(), tc, te, p2)
  +h28 = Equal.trans(Ln.Lane, As.Steps(28n, c, l0), l28a, l28,
    steps.make(28n, Mm.Self{n, 0n, Mm.Clock.new()}, c, St.Var0(), Ck.First(), Tr.Tree.none{}, St.Input(n, more), Ck.Label(), clr, te, p1),
    made.eq(n, more, Ck.Label(), clr, te, p1))
  +h56 = Equal.trans(Ln.Lane, As.Steps(28n, c, l28), l56a, l56,
    steps.clear.n(S.Made.ss(28n, Ck.First()), 28n, count.ss(Unit{}), f, St.Var0(), z0, St.Vals(), St.Made(n, more), Ck.Label(), tc, te, p2,
      St.zero(n, n, more, As.Bare()), St.ready(n, n, more, As.Bare())),
    Equal.cong(F.Vals(), Ln.Lane, vt => F.Lane.at(f, St.Vals(), vt, Ck.Label(), tc, te, p2), S.Cleared(S.Made.ss(28n, Ck.First()), St.Made(n, more)), St.Clear(n, more), clear.open(n, more)))
  same.eq(59n, Ck.Code(), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0()), l0, begin.at.open(n, more, r, Ck.Ids(), Ck.Label(), St.Var0()),
    same.code(59n, c, Ck.Code(), l0, St.fix.c(n, n, more, As.Bare()),
      same.three(c, l0, l28, l56,
        same.make(28n, Mm.Self{n, 0n, Mm.Clock.new()}, c, St.Var0(), Ck.First(), Tr.Tree.none{}, St.Input(n, more), Ck.Label(), clr, te, p1),
        h28,
        same.clear.n(S.Made.ss(28n, Ck.First()), 28n, count.ss(Unit{}), f, St.Var0(), z0, St.Vals(), St.Made(n, more), Ck.Label(), tc, te, p2,
          St.zero(n, n, more, As.Bare()), St.ready(n, n, more, As.Bare())),
        h56,
        same.tail(f, St.Vals(), St.Clear(n, more), Ck.Label(), Ck.Ids(), n, more, Nat.add(12n, r),
          K.p2.fst(F.Has(f, St.Vals(), 12, Sp.Var(12, Tt.Ty.three())), F.Yes(U32.is_lt(12, F.Fix.n0(f))), St.input(n, n, more, As.Bare())),
          St.number(n, more), St.zero(n, n, more, As.Bare()), neq.one(Unit{}), neq.two(Unit{})))))

def first(+n: U32, +more: List<&2, Sx.Val>, +r: Nat) -> As.Same(59n, Ck.Code(), As.Begin(n, more, Nat.add(71n, r))):
  same.eq(59n, Ck.Code(), As.Begin(n, more, Nat.add(71n, r)), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0()), begin.eq(n, more, r), first.at(n, more, r))

# The last 12 steps from the first test on
# ----------------------------------------

def quiet.code(+k: Nat, +c1: Ln.Code, +c2: Ln.Code, +l: Ln.Lane, ec: {c1 == c2 : Ln.Code}, q: Od.Quiet(k, c1, l)) ->
  Od.Quiet(k, c2, l):
  %ec : Od.Quiet(k, _, l)
  q

def quiet.leave(+f: F.Fix, +vals: F.Vals(), +vt: F.Vals(), +b0: U32, +p: Nat) ->
  Od.Quiet(1n, F.Fix.c(f), F.Lane.at(f, vals, vt, b0, Nil{}, Sx.Term.leave{}, 1n+p)):
  +bs => {==}

def quiet.goto(+k: Nat, +f: F.Fix, +vals: F.Vals(), +vt: F.Vals(), +b0: U32, +to: U32, t: Tt.Tail, +p: Nat,
  +hb: J.Block.at(f, to, t), q: Od.Quiet(k, F.Fix.c(f), F.Lane.at(f, vals, vt, to, Tt.Tail.code(t), Tt.Tail.end(t), p))) ->
  Od.Quiet(1n+k, F.Fix.c(f), F.Lane.at(f, vals, vt, b0, Nil{}, Sx.Term.branch{to}, 1n+p)):
  match t hb q:
    case Tt.Tail{+code, +g, +end} hb q:
      +w = F.Lane.at(f, vals, vt, b0, Nil{}, Sx.Term.branch{to}, p)
      +bs => (%Equal.sym(Maybe<&2, Sx.Block>, Ln.Code.block(F.Fix.c(f), to), Some{Sx.Block{to, Nil{}, code, g, end}}, hb) :
        Od.Quiet.after(Ln.Stepped.on(Maybe.bind(&2, Sx.Block, Ln.Lane, _, +bl => Maybe.map(&2, Tr.Tree<Sx.Val>, Ln.Lane,
          ws => Ln.Lane.enter(w, ws, bl), Ln.Phis.go(Ln.Block.phis(bl), vals, w, F.Fix.c(f), b0))), bs), bs, m => Od.Quiet(k, F.Fix.c(f), m)); ({==}, q))

def quiet.cond(+k: Nat, +f: F.Fix, +vals: F.Vals(), +vt: F.Vals(), +b0: U32, +x: U32, +yes: U32, +no: U32, +b: Bool, t: Tt.Tail, +p: Nat,
  +hx: F.Has(f, vals, x, Sx.Val.bool{b}), +hb: J.Block.at(f, Bool.pick(U32, b, yes, no), t),
  q: Od.Quiet(k, F.Fix.c(f), F.Lane.at(f, vals, vt, Bool.pick(U32, b, yes, no), Tt.Tail.code(t), Tt.Tail.end(t), p))) ->
  Od.Quiet(1n+k, F.Fix.c(f), F.Lane.at(f, vals, vt, b0, Nil{}, Sx.Term.cond{x, yes, no}, 1n+p)):
  match t hb q:
    case Tt.Tail{+code, +g, +end} hb q:
      +to = Bool.pick(U32, b, yes, no)
      +w = F.Lane.at(f, vals, vt, b0, Nil{}, Sx.Term.cond{x, yes, no}, p)
      +bs => (%Equal.sym(Maybe<&2, Sx.Val>, F.Val(f, vals, x), Some{Sx.Val.bool{b}}, hx) :
        Od.Quiet.after(Maybe.bind(&2, Bool, Ln.Stepped, Maybe.bind(&2, Sx.Val, Bool, _, v => Ln.Val.bool(v)),
          y => Ln.Stepped.on(Ln.Lane.goto(w, F.Fix.c(f), Bool.pick(U32, y, yes, no)), bs)), bs, m => Od.Quiet(k, F.Fix.c(f), m));
        %Equal.sym(Maybe<&2, Sx.Block>, Ln.Code.block(F.Fix.c(f), to), Some{Sx.Block{to, Nil{}, code, g, end}}, hb) :
          Od.Quiet.after(Ln.Stepped.on(Maybe.bind(&2, Sx.Block, Ln.Lane, _, +bl => Maybe.map(&2, Tr.Tree<Sx.Val>, Ln.Lane,
            ws => Ln.Lane.enter(w, ws, bl), Ln.Phis.go(Ln.Block.phis(bl), vals, w, F.Fix.c(f), b0))), bs), bs, m => Od.Quiet(k, F.Fix.c(f), m));
        ({==}, q))

def quiet.load(+k: Nat, +f: F.Fix, +vals: F.Vals(), +vt: F.Vals(), +b0: U32, +r: U32, +ty: Sx.Ty, +p: U32, +s: U32, +u: Sx.Ty, +v: Sx.Val, +rest: List<&2, Sx.Ins>, +end: Sx.Term, +left: Nat,
  +hp: F.Has(f, vals, p, Sp.Var(s, u)), +hv: {Tr.Tree.get(Sx.Val, vt, s) == Some{v} : Maybe<&2, Sx.Val>},
  q: Od.Quiet(k, F.Fix.c(f), F.Lane.at(f, Tr.Tree.set(Sx.Val, vals, r, v), vt, b0, rest, end, left))) ->
  Od.Quiet(1n+k, F.Fix.c(f), F.Lane.at(f, vals, vt, b0, Con{Sx.Ins.load{r, ty, p, False{}}, rest}, end, 1n+left)):
  As.quiet.step(k, F.Fix.c(f), F.Lane.at(f, vals, vt, b0, Con{Sx.Ins.load{r, ty, p, False{}}, rest}, end, 1n+left),
    F.Lane.at(f, Tr.Tree.set(Sx.Val, vals, r, v), vt, b0, rest, end, left),
    +bs => Sp.load.var(r, ty, p, s, u, v, F.Lane.at(f, vals, vt, b0, rest, end, left), F.Fix.c(f), bs, hp, hv), q)

def quiet.pure(+k: Nat, +f: F.Fix, +vals: F.Vals(), +vt: F.Vals(), +b0: U32, +r: U32, +ty: Sx.Ty, +o: Sx.Opc, +xs: List<&2, U32>, +ns: List<&2, U32>, +rest: List<&2, Sx.Ins>, +end: Sx.Term, +left: Nat,
  +vs: List<&2, Sx.Val>, +v: Sx.Val,
  +hxs: {Ln.Lane.values(xs, F.Lane.at(f, vals, vt, b0, rest, end, left), F.Fix.c(f)) == Some{vs} : Maybe<&2, List<&2, Sx.Val>>},
  +ho: {Vl.Val.apply(o, vs, ns, ty, Ln.Code.exact(F.Fix.c(f))) == Some{v} : Maybe<&2, Sx.Val>},
  q: Od.Quiet(k, F.Fix.c(f), F.Lane.at(f, Tr.Tree.set(Sx.Val, vals, r, v), vt, b0, rest, end, left))) ->
  Od.Quiet(1n+k, F.Fix.c(f), F.Lane.at(f, vals, vt, b0, Con{Sx.Ins.pure{r, ty, o, xs, ns}, rest}, end, 1n+left)):
  As.quiet.step(k, F.Fix.c(f), F.Lane.at(f, vals, vt, b0, Con{Sx.Ins.pure{r, ty, o, xs, ns}, rest}, end, 1n+left),
    F.Lane.at(f, Tr.Tree.set(Sx.Val, vals, r, v), vt, b0, rest, end, left),
    +bs => Sp.pure(r, ty, o, xs, ns, F.Lane.at(f, vals, vt, b0, rest, end, left), F.Fix.c(f), bs, vs, v, hxs, ho), q)

def If.no(c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.if{_, _, b, _}:
      b
    case _:
      Sh.Code.end{}

def a.is() -> {Ck.A(Ma.Machine.shader()) == Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, If.no(Ck.A(Ma.Machine.shader())), Sh.Code.end{}} : Sh.Code}:
  {==}

def t.is() -> {Ck.T(Ma.Machine.shader()) == Sh.Exp.var{0} : Sh.Exp}:
  {==}

def z.is() -> {Ck.Z(Ma.Machine.shader()) == Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, If.no(Ck.Z(Ma.Machine.shader())), Sh.Code.end{}} : Sh.Code}:
  {==}

def h0.num() -> {Tt.Code.next(Ck.A(Ma.Machine.shader()), 121) == 155 : U32}:
  {==}

def nc.num() -> {Tt.Code.next(Ck.B(Ma.Machine.shader()), 161) == 2706 : U32}:
  {==}

def fix.ids(+n: U32, +more: List<&2, Sx.Val>) -> {F.Fix.ids(Ck.Fix(n, n, more, As.Bare())) == Ck.Ids() : Sh.Ids}:
  +f = Ck.Fix(n, n, more, As.Bare())
  +fo : F.Fix = F.Fix{Ck.Code(), n, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), n, more, As.Bare()}
  Equal.trans(Sh.Ids, F.Fix.ids(f), F.Fix.ids(fo), Ck.Ids(),
    Equal.cong(F.Fix, Sh.Ids, x => F.Fix.ids(x), f, fo, St.fix.open(n, n, more, As.Bare())),
    fix.ids.of(Ck.Code(), n, Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), n, more, As.Bare()))

def next.if(+ae: Sh.Code, +l: U32) ->
  {Tt.Code.next(Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ae, Sh.Code.end{}}, U32.inc(l)) ==
    Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4)) : U32}:
  {==}

def u32.map(-f: U32 -> U32, +x: U32, +x0: U32, +y0: U32, ex: {x == x0 : U32}, ey: {f(x0) == y0 : U32}) ->
  {f(x) == y0 : U32}:
  Equal.trans(U32, f(x), f(x0), y0, Equal.cong(U32, U32, f, x, x0, ex), ey)

def ss.open() -> {S.Made.ss(28n, Ck.First()) == Con{Ck.First(), S.Made.ss(27n, U32.inc(Ck.First()))} : List<&2, U32>}:
  {==}

def zeros.open() -> {S.Zeros(28n) == Con{0, S.Zeros(27n)} : List<&2, U32>}:
  {==}

def var0.has(+f: F.Fix, +vals: F.Vals(), +s: U32, +rest: List<&2, U32>, h: F.Vars(Con{s, rest}, 0, f, vals)) ->
  F.Has(f, vals, Sh.Ids.var(F.Fix.ids(f), 0), Sp.Var(s, Tt.Ty.word())):
  match h:
    case ((a, _), _):
      a

def slot0.has(+s: U32, +ss: List<&2, U32>, +v: U32, +vs: List<&2, U32>, +vt: F.Vals(), h: E.Slots(Con{s, ss}, Con{v, vs}, vt)) ->
  {Tr.Tree.get(Sx.Val, vt, s) == Some{Sp.Lit(v)} : Maybe<&2, Sx.Val>}:
  match h:
    case (a, _):
      a

def var0.of(+f: F.Fix, +vals: F.Vals(), +ss: List<&2, U32>, +s: U32, +rest: List<&2, U32>, e: {ss == Con{s, rest} : List<&2, U32>}, h: F.Vars(ss, 0, f, vals)) ->
  F.Has(f, vals, Sh.Ids.var(F.Fix.ids(f), 0), Sp.Var(s, Tt.Ty.word())):
  var0.has(f, vals, s, rest, (%e : F.Vars(_, 0, f, vals); h))

def has.const(+f: F.Fix, +vals: F.Vals(), +id1: Sh.Ids, +id2: Sh.Ids, +v: Sx.Val, e: {id1 == id2 : Sh.Ids}, h: F.Has(f, vals, Sh.Ids.const(id2, 0), v)) ->
  F.Has(f, vals, Sh.Ids.const(id1, 0), v):
  %Equal.sym(Sh.Ids, id1, id2, e) : F.Has(f, vals, Sh.Ids.const(_, 0), v)
  h

def slot0.of(+ss: List<&2, U32>, +s: U32, +sr: List<&2, U32>, +zs: List<&2, U32>, +v: U32, +zr: List<&2, U32>, +vt: F.Vals(),
  es: {ss == Con{s, sr} : List<&2, U32>}, ez: {zs == Con{v, zr} : List<&2, U32>}, h: E.Slots(ss, zs, vt)) ->
  {Tr.Tree.get(Sx.Val, vt, s) == Some{Sp.Lit(v)} : Maybe<&2, Sx.Val>}:
  slot0.has(s, sr, v, zr, vt, (%es : E.Slots(_, Con{v, zr}, vt); %ez : E.Slots(ss, _, vt); h))

def placed.rw(+a1: Sh.Code, +a2: Sh.Code, +t1: Sh.Exp, +t2: Sh.Exp, +b: Sh.Code, +c1: Sh.Code, +c2: Sh.Code, +f: F.Fix, +l: U32,
  ea: {a1 == a2 : Sh.Code}, et: {t1 == t2 : Sh.Exp}, ec: {c1 == c2 : Sh.Code},
  p: C.Placed(S.Shader.rest(a1, t1, b, c1, F.Fix.ids(f), l), f)) ->
  C.Placed(S.Shader.rest(a2, t2, b, c2, F.Fix.ids(f), l), f):
  %ea : C.Placed(S.Shader.rest(_, t2, b, c2, F.Fix.ids(f), l), f)
  %et : C.Placed(S.Shader.rest(a1, _, b, c2, F.Fix.ids(f), l), f)
  %ec : C.Placed(S.Shader.rest(a1, t1, b, _, F.Fix.ids(f), l), f)
  p

def Z.tail(+ids: Sh.Ids, +nc: U32) -> Tt.Tail:
  +n1 = U32.inc(nc)
  +lz = U32.inc(n1)
  Tt.Tail{[Sx.Ins.load{nc, Tt.Ty.three(), 12, False{}},
    Sx.Ins.pure{n1, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [nc], [0]},
    Tt.Test.ins(n1, ids, U32.add(lz, 3))],
    Sx.Merge.selection{lz},
    Sx.Term.cond{U32.add(lz, 3), U32.add(lz, 1), U32.add(lz, 2)}}

def rest.from(+f: F.Fix, +ae: Sh.Code, +sb: Sh.Code, +ze: Sh.Code, +l: U32, +vals: F.Vals(), +vt: F.Vals(), +n: U32, +more: List<&2, Sx.Val>, +r: Nat,
  +ho: As.Yes(As.Other(n)),
  +pl: C.Placed(S.Shader.rest(Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ae, Sh.Code.end{}}, Sh.Exp.var{0}, sb, Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ze, Sh.Code.end{}}, F.Fix.ids(f), l), f),
  +hv0: F.Has(f, vals, Sh.Ids.var(F.Fix.ids(f), 0), Sp.Var(Ck.First(), Tt.Ty.word())),
  +hs0: {Tr.Tree.get(Sx.Val, vt, Ck.First()) == Some{Sp.Lit(0)} : Maybe<&2, Sx.Val>},
  +hz: F.Has(f, vals, Sh.Ids.const(F.Fix.ids(f), 0), Sp.Lit(0)),
  +hi: F.Has(f, vals, 12, Sp.Var(12, Tt.Ty.three())),
  +hn: {Tr.Tree.get(Sx.Val, vt, 12) == Some{St.Number(n, more)} : Maybe<&2, Sx.Val>},
  +ev1: {U32.is_eq(Sh.Ids.var(F.Fix.ids(f), 0), U32.inc(l)) == False{} : Bool},
  +ev2: {U32.is_eq(Sh.Ids.var(F.Fix.ids(f), 0), U32.inc(U32.inc(l))) == False{} : Bool},
  +ev3: {U32.is_eq(Sh.Ids.var(F.Fix.ids(f), 0), U32.add(U32.inc(U32.inc(U32.inc(l))), 3)) == False{} : Bool},
  +ez1: {U32.is_eq(Sh.Ids.const(F.Fix.ids(f), 0), U32.inc(l)) == False{} : Bool},
  +ez2: {U32.is_eq(Sh.Ids.const(F.Fix.ids(f), 0), U32.inc(U32.inc(l))) == False{} : Bool},
  +ez3: {U32.is_eq(Sh.Ids.const(F.Fix.ids(f), 0), U32.add(U32.inc(U32.inc(U32.inc(l))), 3)) == False{} : Bool},
  +ez4: {U32.is_eq(Sh.Ids.const(F.Fix.ids(f), 0), U32.add(Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4)), 4)) == False{} : Bool},
  +ez5: {U32.is_eq(Sh.Ids.const(F.Fix.ids(f), 0), U32.inc(U32.add(Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4)), 4))) == False{} : Bool},
  +ez6: {U32.is_eq(Sh.Ids.const(F.Fix.ids(f), 0), Tt.Code.next(sb, U32.inc(U32.inc(U32.add(Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4)), 4))))) == False{} : Bool},
  +ez7: {U32.is_eq(Sh.Ids.const(F.Fix.ids(f), 0), U32.inc(Tt.Code.next(sb, U32.inc(U32.inc(U32.add(Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4)), 4)))))) == False{} : Bool},
  +ei1: {U32.is_eq(12, U32.inc(l)) == False{} : Bool},
  +ei2: {U32.is_eq(12, U32.inc(U32.inc(l))) == False{} : Bool},
  +ei3: {U32.is_eq(12, U32.add(U32.inc(U32.inc(U32.inc(l))), 3)) == False{} : Bool},
  +ei4: {U32.is_eq(12, U32.add(Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4)), 4)) == False{} : Bool},
  +ei5: {U32.is_eq(12, U32.inc(U32.add(Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4)), 4))) == False{} : Bool}) ->
  Od.Quiet(12n, F.Fix.c(f), F.Lane.at(f, Tail.vals(vals, l, n, more), vt, l, Nil{}, Tail.end(l), Nat.add(12n, r))):
  +ids = F.Fix.ids(f)
  +l1 = U32.inc(l)
  +l2 = U32.inc(l1)
  +la = U32.inc(l2)
  +lc = U32.add(la, 3)
  +h0 = Tt.Code.next(ae, U32.add(la, 4))
  +hl = U32.add(h0, 4)
  +hy = U32.inc(hl)
  +nb = U32.inc(hy)
  +nc = Tt.Code.next(sb, nb)
  +n1 = U32.inc(nc)
  +lz = U32.inc(n1)
  +zc = U32.add(lz, 3)
  +v0 = Sh.Ids.var(ids, 0)
  +z0 = Sh.Ids.const(ids, 0)
  +zt = Z.tail(ids, nc)
  +r5 = Tt.Code.blocks(Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ze, Sh.Code.end{}}, ids, nc, 0, 0, Tt.Tail.leave(), Nil{})
  +r4 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(h0, 3), zt), r5}
  +r3 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(h0, 2), Tt.Tail.goto(h0)), r4}
  +tb = Tt.Code.body(sb, ids, nb, Tt.Tail.goto(U32.add(h0, 2)))
  +r2 = Tt.Code.blocks(sb, ids, nb, 0, 0, Tt.Tail.goto(U32.add(h0, 2)), r3)
  +r1 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(h0, 1), tb), r2}
  +lp : List<&2, Sx.Block> = Con{Tt.Tail.block(h0, Lo.Head(Sh.Exp.var{0}, ids, h0)), r1}
  +ra3 : List<&2, Sx.Block> = Con{Tt.Tail.block(la, Tt.Tail.goto(h0)), lp}
  +ra2 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(la, 2), Tt.Code.body(ae, ids, U32.add(la, 4), Tt.Tail.goto(la))), Tt.Code.blocks(ae, ids, U32.add(la, 4), 0, 0, Tt.Tail.goto(la), ra3)}
  +b1 = C.placed.head(f, U32.add(la, 1), Tt.Tail.goto(la), ra2, pl)
  +pa3 = C.placed.rest(ae, f, U32.add(la, 4), 0, 0, Tt.Tail.goto(la), ra3,
    C.placed.next(f, Tt.Tail.block(U32.add(la, 2), Tt.Code.body(ae, ids, U32.add(la, 4), Tt.Tail.goto(la))), Tt.Code.blocks(ae, ids, U32.add(la, 4), 0, 0, Tt.Tail.goto(la), ra3),
      C.placed.next(f, Tt.Tail.block(U32.add(la, 1), Tt.Tail.goto(la)), ra2, pl)))
  +b2 = C.placed.head(f, la, Tt.Tail.goto(h0), lp, pa3)
  +plp = C.placed.next(f, Tt.Tail.block(la, Tt.Tail.goto(h0)), lp, pa3)
  +b3 = C.placed.head(f, h0, Lo.Head(Sh.Exp.var{0}, ids, h0), r1, plp)
  +pr4 = C.placed.next(f, Tt.Tail.block(U32.add(h0, 2), Tt.Tail.goto(h0)), r4,
    C.placed.rest(sb, f, nb, 0, 0, Tt.Tail.goto(U32.add(h0, 2)), r3,
      C.placed.next(f, Tt.Tail.block(U32.add(h0, 1), tb), r2,
        C.placed.next(f, Tt.Tail.block(h0, Lo.Head(Sh.Exp.var{0}, ids, h0)), r1, plp))))
  +b4 = C.placed.head(f, U32.add(h0, 3), zt, r5, pr4)
  +pr5 = C.placed.next(f, Tt.Tail.block(U32.add(h0, 3), zt), r5, pr4)
  +rz3 : List<&2, Sx.Block> = Con{Tt.Tail.block(lz, Tt.Tail.leave()), Nil{}}
  +rz2 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(lz, 2), Tt.Code.body(ze, ids, U32.add(lz, 4), Tt.Tail.goto(lz))), Tt.Code.blocks(ze, ids, U32.add(lz, 4), 0, 0, Tt.Tail.goto(lz), rz3)}
  +b5 = C.placed.head(f, U32.add(lz, 1), Tt.Tail.goto(lz), rz2, pr5)
  +pz3 = C.placed.rest(ze, f, U32.add(lz, 4), 0, 0, Tt.Tail.goto(lz), rz3,
    C.placed.next(f, Tt.Tail.block(U32.add(lz, 2), Tt.Code.body(ze, ids, U32.add(lz, 4), Tt.Tail.goto(lz))), Tt.Code.blocks(ze, ids, U32.add(lz, 4), 0, 0, Tt.Tail.goto(lz), rz3),
      C.placed.next(f, Tt.Tail.block(U32.add(lz, 1), Tt.Tail.goto(lz)), rz2, pr5)))
  +b6 = C.placed.head(f, lz, Tt.Tail.leave(), Nil{}, pz3)
  +vs1 = Tr.Tree.set(Sx.Val, vals, l1, St.Number(n, more))
  +vs2 = Tr.Tree.set(Sx.Val, vs1, l2, Sp.Lit(n))
  +vs59 = Tr.Tree.set(Sx.Val, vs2, lc, Sx.Val.bool{As.Other(n)})
  +vs63 = Tr.Tree.set(Sx.Val, vs59, hl, Sp.Lit(0))
  +vs64 = Tr.Tree.set(Sx.Val, vs63, hy, Sx.Val.bool{False{}})
  +vs66 = Tr.Tree.set(Sx.Val, vs64, nc, St.Number(n, more))
  +vs67 = Tr.Tree.set(Sx.Val, vs66, n1, Sp.Lit(n))
  +vs68 = Tr.Tree.set(Sx.Val, vs67, zc, Sx.Val.bool{As.Other(n)})
  +hv0_59 = F.keep(f, vs2, lc, Sx.Val.bool{As.Other(n)}, v0, Sp.Var(Ck.First(), Tt.Ty.word()),
    F.keep(f, vs1, l2, Sp.Lit(n), v0, Sp.Var(Ck.First(), Tt.Ty.word()),
      F.keep(f, vals, l1, St.Number(n, more), v0, Sp.Var(Ck.First(), Tt.Ty.word()), hv0, ev1), ev2), ev3)
  +hz59 = F.keep(f, vs2, lc, Sx.Val.bool{As.Other(n)}, z0, Sp.Lit(0),
    F.keep(f, vs1, l2, Sp.Lit(n), z0, Sp.Lit(0),
      F.keep(f, vals, l1, St.Number(n, more), z0, Sp.Lit(0), hz, ez1), ez2), ez3)
  +hz63 = F.keep(f, vs59, hl, Sp.Lit(0), z0, Sp.Lit(0), hz59, ez4)
  +hz64 = F.keep(f, vs63, hy, Sx.Val.bool{False{}}, z0, Sp.Lit(0), hz63, ez5)
  +hz67 = F.keep(f, vs66, n1, Sp.Lit(n), z0, Sp.Lit(0), F.keep(f, vs64, nc, St.Number(n, more), z0, Sp.Lit(0), hz64, ez6), ez7)
  +hi64 = F.keep(f, vs63, hy, Sx.Val.bool{False{}}, 12, Sp.Var(12, Tt.Ty.three()),
    F.keep(f, vs59, hl, Sp.Lit(0), 12, Sp.Var(12, Tt.Ty.three()),
      F.keep(f, vs2, lc, Sx.Val.bool{As.Other(n)}, 12, Sp.Var(12, Tt.Ty.three()),
        F.keep(f, vs1, l2, Sp.Lit(n), 12, Sp.Var(12, Tt.Ty.three()),
          F.keep(f, vals, l1, St.Number(n, more), 12, Sp.Var(12, Tt.Ty.three()), hi, ei1), ei2), ei3), ei4), ei5)
  +le64 : Sx.Term = Sx.Term.cond{hy, U32.add(h0, 1), U32.add(h0, 3)}
  +ze68 : Sx.Term = Sx.Term.cond{zc, U32.add(lz, 1), U32.add(lz, 2)}
  +zi2 : Sx.Ins = Sx.Ins.pure{n1, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [nc], [0]}
  +zi3 = Tt.Test.ins(n1, ids, zc)
  quiet.cond(11n, f, vs59, vt, l, lc, U32.add(la, 1), U32.add(la, 2), True{}, Tt.Tail.goto(la), Nat.add(11n, r),
    (%ho : F.Has(f, vs59, lc, Sx.Val.bool{_}); F.has.new(f, vs2, lc, Sx.Val.bool{As.Other(n)})), b1,
    quiet.goto(10n, f, vs59, vt, U32.add(la, 1), la, Tt.Tail.goto(h0), Nat.add(10n, r), b2,
      quiet.goto(9n, f, vs59, vt, la, h0, Lo.Head(Sh.Exp.var{0}, ids, h0), Nat.add(9n, r), b3,
        quiet.load(8n, f, vs59, vt, h0, hl, Tt.Ty.word(), v0, Ck.First(), Tt.Ty.word(), Sp.Lit(0), [Tt.Test.ins(hl, ids, hy)], le64, Nat.add(8n, r), hv0_59, hs0,
          quiet.pure(7n, f, vs63, vt, h0, hy, Tt.Ty.bool(), Sx.Opc.INotEqual{}, [hl, z0], Nil{}, Nil{}, le64, Nat.add(7n, r), [Sp.Lit(0), Sp.Lit(0)], Sx.Val.bool{False{}},
            Sp.values.two(F.Lane.at(f, vs63, vt, h0, Nil{}, le64, Nat.add(7n, r)), F.Fix.c(f), hl, z0, Sp.Lit(0), Sp.Lit(0), F.has.new(f, vs59, hl, Sp.Lit(0)), hz63), {==},
            quiet.cond(6n, f, vs64, vt, h0, hy, U32.add(h0, 1), U32.add(h0, 3), False{}, zt, Nat.add(6n, r), F.has.new(f, vs63, hy, Sx.Val.bool{False{}}), b4,
              quiet.load(5n, f, vs64, vt, U32.add(h0, 3), nc, Tt.Ty.three(), 12, 12, Tt.Ty.three(), St.Number(n, more), [zi2, zi3], ze68, Nat.add(5n, r), hi64, hn,
                quiet.pure(4n, f, vs66, vt, U32.add(h0, 3), n1, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [nc], [0], [zi3], ze68, Nat.add(4n, r), [St.Number(n, more)], Sp.Lit(n),
                  Sp.values.one(F.Lane.at(f, vs66, vt, U32.add(h0, 3), [zi3], ze68, Nat.add(4n, r)), F.Fix.c(f), nc, St.Number(n, more), F.has.new(f, vs64, nc, St.Number(n, more))), {==},
                  quiet.pure(3n, f, vs67, vt, U32.add(h0, 3), zc, Tt.Ty.bool(), Sx.Opc.INotEqual{}, [n1, z0], Nil{}, Nil{}, ze68, Nat.add(3n, r), [Sp.Lit(n), Sp.Lit(0)], Sx.Val.bool{As.Other(n)},
                    Sp.values.two(F.Lane.at(f, vs67, vt, U32.add(h0, 3), Nil{}, ze68, Nat.add(3n, r)), F.Fix.c(f), n1, z0, Sp.Lit(n), Sp.Lit(0), F.has.new(f, vs66, n1, Sp.Lit(n)), hz67), {==},
                    quiet.cond(2n, f, vs68, vt, U32.add(h0, 3), zc, U32.add(lz, 1), U32.add(lz, 2), True{}, Tt.Tail.goto(lz), Nat.add(2n, r),
                      (%ho : F.Has(f, vs68, zc, Sx.Val.bool{_}); F.has.new(f, vs67, zc, Sx.Val.bool{As.Other(n)})), b5,
                      quiet.goto(1n, f, vs68, vt, U32.add(lz, 1), lz, Tt.Tail.leave(), Nat.add(1n, r), b6,
                        quiet.leave(f, vs68, vt, lz, r))))))))))))

def h0.is() -> {Tt.Code.next(If.no(Ck.A(Ma.Machine.shader())), U32.add(U32.inc(U32.inc(U32.inc(Ck.Label()))), 4)) == 155 : U32}:
  +ae = If.no(Ck.A(Ma.Machine.shader()))
  +sa : Sh.Code = Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ae, Sh.Code.end{}}
  +h0 = Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(Ck.Label()))), 4))
  +el1 = u32.map(x => U32.inc(x), Ck.Label(), 120, 121, Ck.label.is(), {==})
  Equal.trans(U32, h0, Tt.Code.next(sa, U32.inc(Ck.Label())), 155,
    Equal.sym(U32, Tt.Code.next(sa, U32.inc(Ck.Label())), h0, next.if(ae, Ck.Label())),
    Equal.trans(U32, Tt.Code.next(sa, U32.inc(Ck.Label())), Tt.Code.next(Ck.A(Ma.Machine.shader()), U32.inc(Ck.Label())), 155,
      Equal.cong(Sh.Code, U32, x => Tt.Code.next(x, U32.inc(Ck.Label())), sa, Ck.A(Ma.Machine.shader()), Equal.sym(Sh.Code, Ck.A(Ma.Machine.shader()), sa, a.is())),
      u32.map(x => Tt.Code.next(Ck.A(Ma.Machine.shader()), x), U32.inc(Ck.Label()), 121, 155, el1, h0.num())))

def nc.is() -> {Tt.Code.next(Ck.B(Ma.Machine.shader()), U32.inc(U32.inc(U32.add(Tt.Code.next(If.no(Ck.A(Ma.Machine.shader())), U32.add(U32.inc(U32.inc(U32.inc(Ck.Label()))), 4)), 4)))) == 2706 : U32}:
  +h0 = Tt.Code.next(If.no(Ck.A(Ma.Machine.shader())), U32.add(U32.inc(U32.inc(U32.inc(Ck.Label()))), 4))
  +nb = U32.inc(U32.inc(U32.add(h0, 4)))
  +enb = u32.map(x => U32.inc(U32.inc(U32.add(x, 4))), h0, 155, 161, h0.is(), {==})
  u32.map(x => Tt.Code.next(Ck.B(Ma.Machine.shader()), x), nb, 161, 2706, enb, nc.num())

def fix.var0(+n: U32, +more: List<&2, Sx.Val>) -> {Sh.Ids.var(F.Fix.ids(Ck.Fix(n, n, more, As.Bare())), 0) == 92 : U32}:
  +ids = F.Fix.ids(Ck.Fix(n, n, more, As.Bare()))
  Equal.trans(U32, Sh.Ids.var(ids, 0), Sh.Ids.var(Ck.Ids(), 0), 92,
    Equal.cong(Sh.Ids, U32, x => Sh.Ids.var(x, 0), ids, Ck.Ids(), fix.ids(n, more)),
    Equal.trans(U32, Sh.Ids.var(Ck.Ids(), 0), St.Var0(), 92, var0.eq(Unit{}), var0.is()))

def fix.const0(+n: U32, +more: List<&2, Sx.Val>) -> {Sh.Ids.const(F.Fix.ids(Ck.Fix(n, n, more, As.Bare())), 0) == 18 : U32}:
  +ids = F.Fix.ids(Ck.Fix(n, n, more, As.Bare()))
  Equal.trans(U32, Sh.Ids.const(ids, 0), Sh.Ids.const(Ck.Ids(), 0), 18,
    Equal.cong(Sh.Ids, U32, x => Sh.Ids.const(x, 0), ids, Ck.Ids(), fix.ids(n, more)),
    const.zero.is(Unit{}))

def rest.run(+f: F.Fix, +sa: Sh.Code, +st: Sh.Exp, +sb: Sh.Code, +sc: Sh.Code, +ae: Sh.Code, +ze: Sh.Code, +l: U32, +vals: F.Vals(), +vt: F.Vals(), +n: U32, +more: List<&2, Sx.Val>, +r: Nat,
  +ho: As.Yes(As.Other(n)),
  +ea: {sa == Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ae, Sh.Code.end{}} : Sh.Code},
  +et: {st == Sh.Exp.var{0} : Sh.Exp},
  +ec: {sc == Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ze, Sh.Code.end{}} : Sh.Code},
  +pl: C.Placed(S.Shader.rest(sa, st, sb, sc, F.Fix.ids(f), l), f),
  +hv0: F.Has(f, vals, Sh.Ids.var(F.Fix.ids(f), 0), Sp.Var(Ck.First(), Tt.Ty.word())),
  +hs0: {Tr.Tree.get(Sx.Val, vt, Ck.First()) == Some{Sp.Lit(0)} : Maybe<&2, Sx.Val>},
  +hz: F.Has(f, vals, Sh.Ids.const(F.Fix.ids(f), 0), Sp.Lit(0)),
  +hi: F.Has(f, vals, 12, Sp.Var(12, Tt.Ty.three())),
  +hn: {Tr.Tree.get(Sx.Val, vt, 12) == Some{St.Number(n, more)} : Maybe<&2, Sx.Val>},
  +el: {l == 120 : U32},
  +eh0: {Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4)) == 155 : U32},
  +enc: {Tt.Code.next(sb, U32.inc(U32.inc(U32.add(Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4)), 4)))) == 2706 : U32},
  +ev0: {Sh.Ids.var(F.Fix.ids(f), 0) == 92 : U32},
  +ez0: {Sh.Ids.const(F.Fix.ids(f), 0) == 18 : U32}) ->
  Od.Quiet(12n, F.Fix.c(f), F.Lane.at(f, Tail.vals(vals, l, n, more), vt, l, Nil{}, Tail.end(l), Nat.add(12n, r))):
  +ids = F.Fix.ids(f)
  +h0 = Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4))
  +nc = Tt.Code.next(sb, U32.inc(U32.inc(U32.add(h0, 4))))
  +el1 = u32.map(x => U32.inc(x), l, 120, 121, el, {==})
  +el2 = u32.map(x => U32.inc(U32.inc(x)), l, 120, 122, el, {==})
  +elc = u32.map(x => U32.add(U32.inc(U32.inc(U32.inc(x))), 3), l, 120, 126, el, {==})
  +ehl = u32.map(x => U32.add(x, 4), h0, 155, 159, eh0, {==})
  +ehy = u32.map(x => U32.inc(U32.add(x, 4)), h0, 155, 160, eh0, {==})
  +en1 = u32.map(x => U32.inc(x), nc, 2706, 2707, enc, {==})
  rest.from(f, ae, sb, ze, l, vals, vt, n, more, r, ho,
    placed.rw(sa, Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ae, Sh.Code.end{}}, st, Sh.Exp.var{0}, sb, sc, Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ze, Sh.Code.end{}}, f, l, ea, et, ec, pl),
    hv0, hs0, hz, hi, hn,
    neq.u32(Sh.Ids.var(ids, 0), 92, U32.inc(l), 121, ev0, el1, {==}),
    neq.u32(Sh.Ids.var(ids, 0), 92, U32.inc(U32.inc(l)), 122, ev0, el2, {==}),
    neq.u32(Sh.Ids.var(ids, 0), 92, U32.add(U32.inc(U32.inc(U32.inc(l))), 3), 126, ev0, elc, {==}),
    neq.u32(Sh.Ids.const(ids, 0), 18, U32.inc(l), 121, ez0, el1, {==}),
    neq.u32(Sh.Ids.const(ids, 0), 18, U32.inc(U32.inc(l)), 122, ez0, el2, {==}),
    neq.u32(Sh.Ids.const(ids, 0), 18, U32.add(U32.inc(U32.inc(U32.inc(l))), 3), 126, ez0, elc, {==}),
    neq.u32(Sh.Ids.const(ids, 0), 18, U32.add(h0, 4), 159, ez0, ehl, {==}),
    neq.u32(Sh.Ids.const(ids, 0), 18, U32.inc(U32.add(h0, 4)), 160, ez0, ehy, {==}),
    neq.u32(Sh.Ids.const(ids, 0), 18, nc, 2706, ez0, enc, {==}),
    neq.u32(Sh.Ids.const(ids, 0), 18, U32.inc(nc), 2707, ez0, en1, {==}),
    neq.u32(12, 12, U32.inc(l), 121, {==}, el1, {==}),
    neq.u32(12, 12, U32.inc(U32.inc(l)), 122, {==}, el2, {==}),
    neq.u32(12, 12, U32.add(U32.inc(U32.inc(U32.inc(l))), 3), 126, {==}, elc, {==}),
    neq.u32(12, 12, U32.add(h0, 4), 159, {==}, ehl, {==}),
    neq.u32(12, 12, U32.inc(U32.add(h0, 4)), 160, {==}, ehy, {==}))

def rest(+n: U32, +more: List<&2, Sx.Val>, +r: Nat, +ho: As.Yes(As.Other(n))) ->
  Od.Quiet(12n, Ck.Code(), F.Lane.at(Ck.Fix(n, n, more, As.Bare()), Tail.vals(St.Vals(), Ck.Label(), n, more), St.Clear(n, more), Ck.Label(), Nil{}, Tail.end(Ck.Label()), Nat.add(12n, r))):
  +f = Ck.Fix(n, n, more, As.Bare())
  quiet.code(12n, F.Fix.c(f), Ck.Code(), F.Lane.at(f, Tail.vals(St.Vals(), Ck.Label(), n, more), St.Clear(n, more), Ck.Label(), Nil{}, Tail.end(Ck.Label()), Nat.add(12n, r)), St.fix.c(n, n, more, As.Bare()),
    rest.run(f, Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), If.no(Ck.A(Ma.Machine.shader())), If.no(Ck.Z(Ma.Machine.shader())), Ck.Label(), St.Vals(), St.Clear(n, more), n, more, r, ho,
      a.is(), t.is(), z.is(), Tn.placed(n, n, more, As.Bare()),
      var0.of(f, St.Vals(), S.Made.ss(28n, Ck.First()), Ck.First(), S.Made.ss(27n, U32.inc(Ck.First())), ss.open(), St.vars(n, n, more, As.Bare())),
      slot0.of(S.Made.ss(28n, Ck.First()), Ck.First(), S.Made.ss(27n, U32.inc(Ck.First())), S.Zeros(28n), 0, S.Zeros(27n), St.Clear(n, more), ss.open(), zeros.open(), St.slots(n, more)),
      has.const(f, St.Vals(), F.Fix.ids(f), Ck.Ids(), Sp.Lit(0), fix.ids(n, more), St.zero(n, n, more, As.Bare())),
      K.p2.fst(F.Has(f, St.Vals(), 12, Sp.Var(12, Tt.Ty.three())), F.Yes(U32.is_lt(12, F.Fix.n0(f))), St.input(n, n, more, As.Bare())),
      St.number(n, more), Ck.label.is(), h0.is(), nc.is(), fix.var0(n, more), fix.const0(n, more)))

# LAW: a lane whose number is not 0 ends within 71 steps
def quiet(+n: U32, +more: List<&2, Sx.Val>, +r: Nat, +h: As.Yes(As.Other(n))) -> Od.Quiet(71n, Ck.Code(), As.Begin(n, more, Nat.add(71n, r))):
  As.skip.to(59n, 12n, 71n, Ck.Code(), As.Begin(n, more, Nat.add(71n, r)),
    F.Lane.at(Ck.Fix(n, n, more, As.Bare()), Tail.vals(St.Vals(), Ck.Label(), n, more), St.Clear(n, more), Ck.Label(), Nil{}, Tail.end(Ck.Label()), Nat.add(12n, r)),
    {==}, first.steps(n, more, r), first(n, more, r), rest(n, more, r, h))
