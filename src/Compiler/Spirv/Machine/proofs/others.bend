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

def if.lane(ae: Sh.Code) -> Sh.Code:
  Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ae, Sh.Code.end{}}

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

def same.eq(+j: Nat, +c: Ln.Code, +l: Ln.Lane, +m: Ln.Lane, e: {l == m : Ln.Lane}, h: As.Same(j, c, m)) -> As.Same(j, c, l):
  %Equal.sym(Ln.Lane, l, m, e) : As.Same(j, c, _)
  h

def next.of(+c: Ln.Code, +l: Ln.Lane, +m: Ln.Lane,
  e: {Ln.Lane.step(l, c, As.Bare()) == Some{Ln.Stepped{Some{m}, As.Bare()}} : Maybe<&2, Ln.Stepped>}) -> {As.Next(c, l) == m : Ln.Lane}:
  %e : {As.Step(Ln.Lane.step(l, c, As.Bare()), l) == As.Step(_, l) : Ln.Lane}
  {==}

def step.same(+c: Ln.Code, +l: Ln.Lane, +m: Ln.Lane, +bs: Mm.Buffers,
  en: {As.Next(c, l) == m : Ln.Lane},
  hb: {Ln.Lane.step(l, c, bs) == Some{Ln.Stepped{Some{m}, bs}} : Maybe<&2, Ln.Stepped>}) ->
  {Ln.Lane.step(l, c, bs) == Some{Ln.Stepped{Some{As.Next(c, l)}, bs}} : Maybe<&2, Ln.Stepped>}:
  %Equal.sym(Ln.Lane, As.Next(c, l), m, en) : {Ln.Lane.step(l, c, bs) == Some{Ln.Stepped{Some{_}, bs}} : Maybe<&2, Ln.Stepped>}
  hb

def Tail.end(+l: U32) -> Sx.Term:
  +l3 = U32.inc(U32.inc(U32.inc(l)))
  Sx.Term.cond{U32.add(l3, 3), U32.add(l3, 1), U32.add(l3, 2)}

def Tail.vals(+vals: F.Vals(), +l: U32, +n: U32, +more: List<&2, Sx.Val>) -> F.Vals():
  +l1 = U32.inc(l)
  +l2 = U32.inc(l1)
  +lc = U32.add(U32.inc(l2), 3)
  Tr.Tree.set(Sx.Val, Tr.Tree.set(Sx.Val, Tr.Tree.set(Sx.Val, vals, l1, St.Number(n, more)), l2, Sp.Lit(n)), lc, Sx.Val.bool{As.Other(n)})

def var0.eq(-u: Unit) -> {Sh.Ids.var(Ck.Ids(), 0) == St.Var0() : U32}:
  -t1 = Sh.Ids.var(Ck.Ids(), 0)
  %Equal.sym(U32, St.Var0(), 92, Tn.var0.is()) : {t1 == _ : U32}
  Equal.trans(U32, t1, Sh.Ids.var(Ks.Ids0(), 0), 92,
      (%Ck.ids.is() : {t1 == Sh.Ids.var(_, 0) : U32}; {==}),
      {==})

def const.zero.is(-u: Unit) -> {Sh.Ids.const(Ck.Ids(), 0) == 18 : U32}:
  Equal.trans(U32, Sh.Ids.const(Ck.Ids(), 0), Sh.Ids.const(Ks.Ids0(), 0), 18,
    (%Ck.ids.is() : {Sh.Ids.const(Ck.Ids(), 0) == Sh.Ids.const(_, 0) : U32}; {==}),
    {==})

def If.no(c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.if{_, _, b, _}:
      b
    case _:
      Sh.Code.end{}

def a.is() -> {Ck.A(Ma.Machine.shader()) == Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, If.no(Ck.A(Ma.Machine.shader())), Sh.Code.end{}} : Sh.Code}:
  {==}

def fix.ids(+n: U32, +more: List<&2, Sx.Val>) -> {F.Fix.ids(Ck.Fix(n, n, more, As.Bare())) == Ck.Ids() : Sh.Ids}:
  +f = Ck.Fix(n, n, more, As.Bare())
  +fo : F.Fix = F.Fix{Ck.Code(), n, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), n, more, As.Bare()}
  Equal.trans(Sh.Ids, F.Fix.ids(f), F.Fix.ids(fo), Ck.Ids(),
    (%St.fix.open(n, n, more, As.Bare()) : {F.Fix.ids(f) == F.Fix.ids(_) : Sh.Ids}; {==}),
    {==})

def u32.map(-f: U32 -> U32, +x: U32, +x0: U32, +y0: U32, ex: {x == x0 : U32}, ey: {f(x0) == y0 : U32}) ->
  {f(x) == y0 : U32}:
  %ey : {f(x) == _ : U32}
  Equal.cong(U32, U32, f, x, x0, ex)

def ss.open() -> {S.Made.ss(28n, Ck.First()) == Con{Ck.First(), S.Made.ss(27n, U32.inc(Ck.First()))} : List<&2, U32>}:
  {==}

def h0.is() -> {Tt.Code.next(If.no(Ck.A(Ma.Machine.shader())), U32.add(U32.inc(U32.inc(U32.inc(Ck.Label()))), 4)) == 155 : U32}:
  +t1 = Ck.A(Ma.Machine.shader())
  +ae = If.no(t1)
  +sa : Sh.Code = if.lane(ae)
  +h0 = Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(Ck.Label()))), 4))
  +el1 = u32.map(x => U32.inc(x), Ck.Label(), 120, 121, Ck.label.is(), {==})
  %u32.map(x => Tt.Code.next(t1, x), U32.inc(Ck.Label()), 121, 155, el1, {==}) : {h0 == _ : U32}
  %Equal.sym(Sh.Code, t1, sa, a.is()) : {h0 == Tt.Code.next(_, U32.inc(Ck.Label())) : U32}
  Equal.sym(U32, Tt.Code.next(sa, U32.inc(Ck.Label())), h0, {==})

def neq.u32(+a: U32, +a0: U32, +b: U32, +b0: U32, ea: {a == a0 : U32}, eb: {b == b0 : U32}, e: K.No(U32.is_eq(a0, b0))) ->
  K.No(U32.is_eq(a, b)):
  %e : {U32.is_eq(a, b) == _ : Bool}
  %eb : {U32.is_eq(a, b) == U32.is_eq(a0, _) : Bool}
  Equal.cong(U32, Bool, x => U32.is_eq(x, b), a, a0, ea)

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
    bs => Sp.load.var(r, ty, p, s, u, v, F.Lane.at(f, vals, vt, b0, rest, end, left), F.Fix.c(f), bs, hp, hv), q)

def quiet.pure(+k: Nat, +f: F.Fix, +vals: F.Vals(), +vt: F.Vals(), +b0: U32, +r: U32, +ty: Sx.Ty, +o: Sx.Opc, +xs: List<&2, U32>, +ns: List<&2, U32>, +rest: List<&2, Sx.Ins>, +end: Sx.Term, +left: Nat,
  +vs: List<&2, Sx.Val>, +v: Sx.Val,
  +hxs: {Ln.Lane.values(xs, F.Lane.at(f, vals, vt, b0, rest, end, left), F.Fix.c(f)) == Some{vs} : Maybe<&2, List<&2, Sx.Val>>},
  +ho: {Vl.Val.apply(o, vs, ns, ty, Ln.Code.exact(F.Fix.c(f))) == Some{v} : Maybe<&2, Sx.Val>},
  q: Od.Quiet(k, F.Fix.c(f), F.Lane.at(f, Tr.Tree.set(Sx.Val, vals, r, v), vt, b0, rest, end, left))) ->
  Od.Quiet(1n+k, F.Fix.c(f), F.Lane.at(f, vals, vt, b0, Con{Sx.Ins.pure{r, ty, o, xs, ns}, rest}, end, 1n+left)):
  As.quiet.step(k, F.Fix.c(f), F.Lane.at(f, vals, vt, b0, Con{Sx.Ins.pure{r, ty, o, xs, ns}, rest}, end, 1n+left),
    F.Lane.at(f, Tr.Tree.set(Sx.Val, vals, r, v), vt, b0, rest, end, left),
    bs => Sp.pure(r, ty, o, xs, ns, F.Lane.at(f, vals, vt, b0, rest, end, left), F.Fix.c(f), bs, vs, v, hxs, ho), q)

def rest.run(+f: F.Fix, +sa: Sh.Code, +st: Sh.Exp, +sb: Sh.Code, +sc: Sh.Code, +ae: Sh.Code, +ze: Sh.Code, +l: U32, +vals: F.Vals(), +vt: F.Vals(), +n: U32, +more: List<&2, Sx.Val>, +r: Nat,
  +ho: K.Yes(As.Other(n)),
  +ea: {sa == if.lane(ae) : Sh.Code},
  +et: {st == Sh.Exp.var{0} : Sh.Exp},
  +ec: {sc == if.lane(ze) : Sh.Code},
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
  +t16 = Tt.Tail.leave()
  +t12 = Sp.Var(Ck.First(), Tt.Ty.word())
  +t11: Sx.Val = Sx.Val.bool{False{}}
  +t7 = Sp.Var(12, Tt.Ty.three())
  +t2: Sx.Val = Sx.Val.bool{As.Other(n)}
  +t1 = St.Number(n, more)
  +ids = F.Fix.ids(f)
  +t3 = Sh.Ids.const(ids, 0)
  +h0 = Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4))
  +nc = Tt.Code.next(sb, U32.inc(U32.inc(U32.add(h0, 4))))
  +el1 = u32.map(x => U32.inc(x), l, 120, 121, el, {==})
  +el2 = u32.map(x => U32.inc(U32.inc(x)), l, 120, 122, el, {==})
  +elc = u32.map(x => U32.add(U32.inc(U32.inc(U32.inc(x))), 3), l, 120, 126, el, {==})
  +ehl = u32.map(x => U32.add(x, 4), h0, 155, 159, eh0, {==})
  +ehy = u32.map(x => U32.inc(U32.add(x, 4)), h0, 155, 160, eh0, {==})
  +en1 = u32.map(x => U32.inc(x), nc, 2706, 2707, enc, {==})
  +ids2 = F.Fix.ids(f)
  +l1 = U32.inc(l)
  +l2 = U32.inc(l1)
  +la = U32.inc(l2)
  +t4 = Tt.Tail.goto(la)
  +t9 = Tt.Tail.block(U32.add(la, 2), Tt.Code.body(ae, ids2, U32.add(la, 4), t4))
  +lc = U32.add(la, 3)
  +h02 = Tt.Code.next(ae, U32.add(la, 4))
  +t13 = Tt.Tail.goto(U32.add(h02, 2))
  +t8 = Tt.Tail.goto(h02)
  +t6 = Lo.Head(Sh.Exp.var{0}, ids2, h02)
  +hl = U32.add(h02, 4)
  +hy = U32.inc(hl)
  +nb = U32.inc(hy)
  +nc2 = Tt.Code.next(sb, nb)
  +n1 = U32.inc(nc2)
  +lz = U32.inc(n1)
  +t5 = Tt.Tail.goto(lz)
  +t10 = Tt.Tail.block(U32.add(lz, 2), Tt.Code.body(ze, ids2, U32.add(lz, 4), t5))
  +zc = U32.add(lz, 3)
  +v0 = Sh.Ids.var(ids2, 0)
  +z0 = Sh.Ids.const(ids2, 0)
  +zt = {(+n12 = U32.inc(nc2); +lz2 = U32.inc(n12); Tt.Tail{[Sx.Ins.load{nc2, Tt.Ty.three(), 12, False{}}, Sx.Ins.pure{n12, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [nc2], [0]}, Tt.Test.ins(n12, ids2, U32.add(lz2, 3))], Sx.Merge.selection{lz2}, Sx.Term.cond{U32.add(lz2, 3), U32.add(lz2, 1), U32.add(lz2, 2)}}) : Tt.Tail}
  +r5 = Tt.Code.blocks(if.lane(ze), ids2, nc2, 0, 0, t16, Nil{})
  +r4 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(h02, 3), zt), r5}
  +r3 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(h02, 2), t8), r4}
  +tb = Tt.Code.body(sb, ids2, nb, t13)
  +r2 = Tt.Code.blocks(sb, ids2, nb, 0, 0, t13, r3)
  +r1 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(h02, 1), tb), r2}
  +lp : List<&2, Sx.Block> = Con{Tt.Tail.block(h02, t6), r1}
  +ra3 : List<&2, Sx.Block> = Con{Tt.Tail.block(la, t8), lp}
  +t14 = Tt.Code.blocks(ae, ids2, U32.add(la, 4), 0, 0, t4, ra3)
  +ra2 : List<&2, Sx.Block> = Con{t9, t14}
  +b1 = C.placed.head(f, U32.add(la, 1), t4, ra2, (%ea : C.Placed(S.Shader.rest(_, Sh.Exp.var{0}, sb, if.lane(ze), F.Fix.ids(f), l), f); %et : C.Placed(S.Shader.rest(sa, _, sb, if.lane(ze), F.Fix.ids(f), l), f); %ec : C.Placed(S.Shader.rest(sa, st, sb, _, F.Fix.ids(f), l), f); pl))
  +pa3 = C.placed.rest(ae, f, U32.add(la, 4), 0, 0, t4, ra3, C.placed.next(f, t9, t14, C.placed.next(f, Tt.Tail.block(U32.add(la, 1), t4), ra2, (%ea : C.Placed(S.Shader.rest(_, Sh.Exp.var{0}, sb, if.lane(ze), F.Fix.ids(f), l), f); %et : C.Placed(S.Shader.rest(sa, _, sb, if.lane(ze), F.Fix.ids(f), l), f); %ec : C.Placed(S.Shader.rest(sa, st, sb, _, F.Fix.ids(f), l), f); pl))))
  +b2 = C.placed.head(f, la, t8, lp, pa3)
  +plp = C.placed.next(f, Tt.Tail.block(la, t8), lp, pa3)
  +b3 = C.placed.head(f, h02, t6, r1, plp)
  +pr4 = C.placed.next(f, Tt.Tail.block(U32.add(h02, 2), t8), r4, C.placed.rest(sb, f, nb, 0, 0, t13, r3, C.placed.next(f, Tt.Tail.block(U32.add(h02, 1), tb), r2, C.placed.next(f, Tt.Tail.block(h02, t6), r1, plp))))
  +b4 = C.placed.head(f, U32.add(h02, 3), zt, r5, pr4)
  +pr5 = C.placed.next(f, Tt.Tail.block(U32.add(h02, 3), zt), r5, pr4)
  +rz3 : List<&2, Sx.Block> = Con{Tt.Tail.block(lz, t16), Nil{}}
  +t15 = Tt.Code.blocks(ze, ids2, U32.add(lz, 4), 0, 0, t5, rz3)
  +rz2 : List<&2, Sx.Block> = Con{t10, t15}
  +b5 = C.placed.head(f, U32.add(lz, 1), t5, rz2, pr5)
  +pz3 = C.placed.rest(ze, f, U32.add(lz, 4), 0, 0, t5, rz3, C.placed.next(f, t10, t15, C.placed.next(f, Tt.Tail.block(U32.add(lz, 1), t5), rz2, pr5)))
  +b6 = C.placed.head(f, lz, t16, Nil{}, pz3)
  +vs1 = Tr.Tree.set(Sx.Val, vals, l1, t1)
  +vs2 = Tr.Tree.set(Sx.Val, vs1, l2, Sp.Lit(n))
  +vs59 = Tr.Tree.set(Sx.Val, vs2, lc, t2)
  +vs63 = Tr.Tree.set(Sx.Val, vs59, hl, Sp.Lit(0))
  +vs64 = Tr.Tree.set(Sx.Val, vs63, hy, t11)
  +vs66 = Tr.Tree.set(Sx.Val, vs64, nc2, t1)
  +vs67 = Tr.Tree.set(Sx.Val, vs66, n1, Sp.Lit(n))
  +vs68 = Tr.Tree.set(Sx.Val, vs67, zc, t2)
  +hv0_59 = F.keep(f, vs2, lc, t2, v0, t12, F.keep(f, vs1, l2, Sp.Lit(n), v0, t12, F.keep(f, vals, l1, t1, v0, t12, hv0, neq.u32(Sh.Ids.var(ids, 0), 92, U32.inc(l), 121, ev0, el1, {==})), neq.u32(Sh.Ids.var(ids, 0), 92, U32.inc(U32.inc(l)), 122, ev0, el2, {==})), neq.u32(Sh.Ids.var(ids, 0), 92, U32.add(U32.inc(U32.inc(U32.inc(l))), 3), 126, ev0, elc, {==}))
  +hz59 = F.keep(f, vs2, lc, t2, z0, Sp.Lit(0), F.keep(f, vs1, l2, Sp.Lit(n), z0, Sp.Lit(0), F.keep(f, vals, l1, t1, z0, Sp.Lit(0), hz, neq.u32(t3, 18, U32.inc(l), 121, ez0, el1, {==})), neq.u32(t3, 18, U32.inc(U32.inc(l)), 122, ez0, el2, {==})), neq.u32(t3, 18, U32.add(U32.inc(U32.inc(U32.inc(l))), 3), 126, ez0, elc, {==}))
  +hz63 = F.keep(f, vs59, hl, Sp.Lit(0), z0, Sp.Lit(0), hz59, neq.u32(t3, 18, U32.add(h0, 4), 159, ez0, ehl, {==}))
  +hz64 = F.keep(f, vs63, hy, t11, z0, Sp.Lit(0), hz63, neq.u32(t3, 18, U32.inc(U32.add(h0, 4)), 160, ez0, ehy, {==}))
  +hz67 = F.keep(f, vs66, n1, Sp.Lit(n), z0, Sp.Lit(0), F.keep(f, vs64, nc2, t1, z0, Sp.Lit(0), hz64, neq.u32(t3, 18, nc, 2706, ez0, enc, {==})), neq.u32(t3, 18, U32.inc(nc), 2707, ez0, en1, {==}))
  +hi64 = F.keep(f, vs63, hy, t11, 12, t7, F.keep(f, vs59, hl, Sp.Lit(0), 12, t7, F.keep(f, vs2, lc, t2, 12, t7, F.keep(f, vs1, l2, Sp.Lit(n), 12, t7, F.keep(f, vals, l1, t1, 12, t7, hi, neq.u32(12, 12, U32.inc(l), 121, {==}, el1, {==})), neq.u32(12, 12, U32.inc(U32.inc(l)), 122, {==}, el2, {==})), neq.u32(12, 12, U32.add(U32.inc(U32.inc(U32.inc(l))), 3), 126, {==}, elc, {==})), neq.u32(12, 12, U32.add(h0, 4), 159, {==}, ehl, {==})), neq.u32(12, 12, U32.inc(U32.add(h0, 4)), 160, {==}, ehy, {==}))
  +le64 : Sx.Term = Sx.Term.cond{hy, U32.add(h02, 1), U32.add(h02, 3)}
  +ze68 : Sx.Term = Sx.Term.cond{zc, U32.add(lz, 1), U32.add(lz, 2)}
  +zi2 : Sx.Ins = Sx.Ins.pure{n1, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [nc2], [0]}
  +zi3 = Tt.Test.ins(n1, ids2, zc)
  quiet.cond(11n, f, vs59, vt, l, lc, U32.add(la, 1), U32.add(la, 2), True{}, t4, Nat.add(11n, r), (%ho : F.Has(f, vs59, lc, Sx.Val.bool{_}); F.has.new(f, vs2, lc, t2)), b1, quiet.goto(10n, f, vs59, vt, U32.add(la, 1), la, t8, Nat.add(10n, r), b2, quiet.goto(9n, f, vs59, vt, la, h02, t6, Nat.add(9n, r), b3, quiet.load(8n, f, vs59, vt, h02, hl, Tt.Ty.word(), v0, Ck.First(), Tt.Ty.word(), Sp.Lit(0), [Tt.Test.ins(hl, ids2, hy)], le64, Nat.add(8n, r), hv0_59, hs0, quiet.pure(7n, f, vs63, vt, h02, hy, Tt.Ty.bool(), Sx.Opc.INotEqual{}, [hl, z0], Nil{}, Nil{}, le64, Nat.add(7n, r), [Sp.Lit(0), Sp.Lit(0)], t11, Sp.values.two(F.Lane.at(f, vs63, vt, h02, Nil{}, le64, Nat.add(7n, r)), F.Fix.c(f), hl, z0, Sp.Lit(0), Sp.Lit(0), F.has.new(f, vs59, hl, Sp.Lit(0)), hz63), {==}, quiet.cond(6n, f, vs64, vt, h02, hy, U32.add(h02, 1), U32.add(h02, 3), False{}, zt, Nat.add(6n, r), F.has.new(f, vs63, hy, t11), b4, quiet.load(5n, f, vs64, vt, U32.add(h02, 3), nc2, Tt.Ty.three(), 12, 12, Tt.Ty.three(), t1, [zi2, zi3], ze68, Nat.add(5n, r), hi64, hn, quiet.pure(4n, f, vs66, vt, U32.add(h02, 3), n1, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [nc2], [0], [zi3], ze68, Nat.add(4n, r), [t1], Sp.Lit(n), Sp.values.one(F.Lane.at(f, vs66, vt, U32.add(h02, 3), [zi3], ze68, Nat.add(4n, r)), F.Fix.c(f), nc2, t1, F.has.new(f, vs64, nc2, t1)), {==}, quiet.pure(3n, f, vs67, vt, U32.add(h02, 3), zc, Tt.Ty.bool(), Sx.Opc.INotEqual{}, [n1, z0], Nil{}, Nil{}, ze68, Nat.add(3n, r), [Sp.Lit(n), Sp.Lit(0)], t2, Sp.values.two(F.Lane.at(f, vs67, vt, U32.add(h02, 3), Nil{}, ze68, Nat.add(3n, r)), F.Fix.c(f), n1, z0, Sp.Lit(n), Sp.Lit(0), F.has.new(f, vs66, n1, Sp.Lit(n)), hz67), {==}, quiet.cond(2n, f, vs68, vt, U32.add(h02, 3), zc, U32.add(lz, 1), U32.add(lz, 2), True{}, t5, Nat.add(2n, r), (%ho : F.Has(f, vs68, zc, Sx.Val.bool{_}); F.has.new(f, vs67, zc, t2)), b5, quiet.goto(1n, f, vs68, vt, U32.add(lz, 1), lz, t16, Nat.add(1n, r), b6, bs => {==})))))))))))

def rest(+n: U32, +more: List<&2, Sx.Val>, +r: Nat, +ho: K.Yes(As.Other(n))) ->
  Od.Quiet(12n, Ck.Code(), F.Lane.at(Ck.Fix(n, n, more, As.Bare()), Tail.vals(St.Vals(), Ck.Label(), n, more), St.Clear(n, more), Ck.Label(), Nil{}, Tail.end(Ck.Label()), Nat.add(12n, r))):
  +t3 = Ck.Fix(n, n, more, As.Bare())
  +t2 = St.Clear(n, more)
  +t1 = Ma.Machine.shader()
  +f = t3
  %St.fix.c(n, n, more, As.Bare()) : Od.Quiet(12n, _, F.Lane.at(f, Tail.vals(St.Vals(), Ck.Label(), n, more), t2, Ck.Label(), Nil{}, Tail.end(Ck.Label()), Nat.add(12n, r)))
  rest.run(f, Ck.A(t1), Ck.T(t1), Ck.B(t1), Ck.Z(t1), If.no(Ck.A(t1)), If.no(Ck.Z(t1)), Ck.Label(), St.Vals(), t2, n, more, r, ho, a.is(), {==}, {==}, Tn.placed(n, n, more, As.Bare()), {\{Tuple: \{Tuple: a => _ => _ => a; \{}}; \{}} : @h2: F.Vars(Con{Ck.First(), S.Made.ss(27n, U32.inc(Ck.First()))}, 0, f, St.Vals()) -> F.Has(f, St.Vals(), Sh.Ids.var(F.Fix.ids(f), 0), Sp.Var(Ck.First(), Tt.Ty.word()))}((%ss.open() : F.Vars(_, 0, f, St.Vals()); St.vars(n, n, more, As.Bare()))), {\{Tuple: a => _ => a; \{}} : @h2: E.Slots(Con{Ck.First(), S.Made.ss(27n, U32.inc(Ck.First()))}, Con{0, S.Zeros(27n)}, t2) -> {Tr.Tree.get(Sx.Val, t2, Ck.First()) == Some{Sp.Lit(0)} : Maybe<&2, Sx.Val>}}((%ss.open() : E.Slots(_, Con{0, S.Zeros(27n)}, t2); %{{==} : {S.Zeros(28n) == Con{0, S.Zeros(27n)} : List<&2, U32>}} : E.Slots(S.Made.ss(28n, Ck.First()), _, t2); St.slots(n, more))), (%Equal.sym(Sh.Ids, F.Fix.ids(f), Ck.Ids(), fix.ids(n, more)) : F.Has(f, St.Vals(), Sh.Ids.const(_, 0), Sp.Lit(0)); St.zero(n, n, more, As.Bare())), K.p2.fst(F.Has(f, St.Vals(), 12, Sp.Var(12, Tt.Ty.three())), K.Yes(U32.is_lt(12, F.Fix.n0(f))), St.input(n, n, more, As.Bare())), St.number(n, more), Ck.label.is(), h0.is(), (+h0 = Tt.Code.next(If.no(Ck.A(t1)), U32.add(U32.inc(U32.inc(U32.inc(Ck.Label()))), 4)); +nb = U32.inc(U32.inc(U32.add(h0, 4))); +enb = u32.map(x => U32.inc(U32.inc(U32.add(x, 4))), h0, 155, 161, h0.is(), {==}); u32.map(x => Tt.Code.next(Ck.B(t1), x), nb, 161, 2706, enb, {==})), (+ids = F.Fix.ids(t3); (%Tn.var0.is() : {Sh.Ids.var(ids, 0) == _ : U32}; %var0.eq(Unit{}) : {Sh.Ids.var(ids, 0) == _ : U32}; %fix.ids(n, more) : {Sh.Ids.var(ids, 0) == Sh.Ids.var(_, 0) : U32}; {==})), (+ids2 = F.Fix.ids(t3); (%const.zero.is(Unit{}) : {Sh.Ids.const(ids2, 0) == _ : U32}; %fix.ids(n, more) : {Sh.Ids.const(ids2, 0) == Sh.Ids.const(_, 0) : U32}; {==})))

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
      (bs => {==}, same.make(q, me, c, U32.inc(id), U32.inc(nx), Tr.Tree.set(Sx.Val, vals, id, Sp.Var(nx, Tt.Ty.word())), Tr.Tree.set(Sx.Val, vt, nx, Ln.Ty.blank(Tt.Ty.to_var())), b, rest, end, p))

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
      %steps.clear(more, f, U32.inc(id), zero, vals, vt2, b, rest, end, p, z, h2) : {As.Steps(S.Count(more), F.Fix.c(f), As.Next(F.Fix.c(f), l0)) == _ : Ln.Lane}
      Equal.cong(Ln.Lane, Ln.Lane, x => As.Steps(S.Count(more), F.Fix.c(f), x), As.Next(F.Fix.c(f), l0), l1, en)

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
      +t1 = F.Lane.at(f, vals, vt, b, code, end, left)
      +l0 = F.Lane.at(f, vals, vt, b, Con{Sx.Ins.store{id, zero, False{}}, code}, end, 1n+left)
      +l1 = F.Lane.at(f, vals, vt2, b, code, end, left)
      +en = next.of(F.Fix.c(f), l0, l1, Sp.store.var(id, zero, s, Tt.Ty.word(), Ln.Ty.blank(Tt.Ty.to_var()), Sp.Lit(0), t1, F.Fix.c(f), As.Bare(), a, z, o))
      (+bs => step.same(F.Fix.c(f), l0, l1, bs, en, Sp.store.var(id, zero, s, Tt.Ty.word(), Ln.Ty.blank(Tt.Ty.to_var()), Sp.Lit(0), t1, F.Fix.c(f), bs, a, z, o)),
        same.eq(S.Count(more), F.Fix.c(f), As.Next(F.Fix.c(f), l0), l1, en, same.clear(more, f, U32.inc(id), zero, vals, vt2, b, rest, end, p, z, h2)))

def steps.clear.n(+ss: List<&2, U32>, +j: Nat, e: {S.Count(ss) == j : Nat}, +f: F.Fix, +id: U32, +zero: U32, +vals: F.Vals(), +vt: F.Vals(), +b: U32, +rest: List<&2, Sx.Ins>, +end: Sx.Term, +p: Nat,
  +z: F.Has(f, vals, zero, Sp.Lit(0)), h: S.Ready(ss, id, f, vals, vt)) ->
  {As.Steps(j, F.Fix.c(f), F.Lane.at(f, vals, vt, b, Tt.Vars.clear(j, id, zero, rest), end, Nat.add(j, p))) ==
    F.Lane.at(f, vals, S.Cleared(ss, vt), b, rest, end, p) : Ln.Lane}:
  %e : {As.Steps(_, F.Fix.c(f), F.Lane.at(f, vals, vt, b, Tt.Vars.clear(_, id, zero, rest), end, Nat.add(_, p))) == F.Lane.at(f, vals, S.Cleared(ss, vt), b, rest, end, p) : Ln.Lane}
  steps.clear(ss, f, id, zero, vals, vt, b, rest, end, p, z, h)

def Tail.code(+ids: Sh.Ids, +l: U32) -> List<&2, Sx.Ins>:
  +l1 = U32.inc(l)
  +l2 = U32.inc(l1)
  +l3 = U32.inc(l2)
  [Sx.Ins.load{l1, Tt.Ty.three(), 12, False{}},
   Sx.Ins.pure{l2, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [l1], [0]},
   Tt.Test.ins(l2, ids, U32.add(l3, 3))]

def Tail.make() -> Tt.Tail:
  Tt.Tail{Tt.Vars.make(28n, Sh.Ids.var(Ck.Ids(), 0), Tt.Vars.clear(28n, Sh.Ids.var(Ck.Ids(), 0), Sh.Ids.const(Ck.Ids(), 0), Tail.code(Ck.Ids(), Ck.Label()))), Sx.Merge.selection{U32.inc(U32.inc(U32.inc(Ck.Label())))}, Tail.end(Ck.Label())}


def neq.one(-u: Unit) -> K.No(U32.is_eq(Sh.Ids.const(Ck.Ids(), 0), U32.inc(Ck.Label()))):
  neq.u32(Sh.Ids.const(Ck.Ids(), 0), 18, U32.inc(Ck.Label()), 121, const.zero.is(Unit{}),
    (%Ck.label.is() : {U32.inc(Ck.Label()) == U32.inc(_) : U32}; {==}), {==})

def neq.two(-u: Unit) -> K.No(U32.is_eq(Sh.Ids.const(Ck.Ids(), 0), U32.inc(U32.inc(Ck.Label())))):
  neq.u32(Sh.Ids.const(Ck.Ids(), 0), 18, U32.inc(U32.inc(Ck.Label())), 122, const.zero.is(Unit{}),
    Equal.cong(U32, U32, l => U32.inc(U32.inc(l)), Ck.Label(), 120, Ck.label.is()), {==})

def Begin.at(+n: U32, +more: List<&2, Sx.Val>, +r: Nat, +ids: Sh.Ids, +l: U32, +v0: U32) -> Ln.Lane:
  Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{St.Input(n, more), Ck.First()}, Nil{}, l,
    Tt.Vars.make(28n, v0, Tt.Vars.clear(28n, v0, Sh.Ids.const(ids, 0), Tail.code(ids, l))),
    Tail.end(l), None{}, Nat.add(28n, Nat.add(28n, 3n+Nat.add(12n, r)))}

def begin.of(+n: U32, +more: List<&2, Sx.Val>, +r: Nat, +l: U32, +t: Tt.Tail) -> Ln.Lane:
  Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{St.Input(n, more), Ck.First()}, Nil{}, l, Tt.Tail.code(t), Tt.Tail.end(t), None{}, Nat.add(71n, r)}

def begin.eq(+n: U32, +more: List<&2, Sx.Val>, +r: Nat) -> {As.Begin(n, more, Nat.add(71n, r)) == Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0()) : Ln.Lane}:
  -t1: Tt.Tail = Tt.Tail{Tail.code(Ck.Ids(), Ck.Label()), Sx.Merge.selection{U32.inc(U32.inc(U32.inc(Ck.Label())))}, Tail.end(Ck.Label())}
  +ht : Tt.Tail = Tail.make()
  %Equal.trans(Ln.Lane, begin.of(n, more, r, Ck.Label(), ht), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), Sh.Ids.var(Ck.Ids(), 0)), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0()),
        {==},
        Equal.cong(U32, Ln.Lane, v => Begin.at(n, more, r, Ck.Ids(), Ck.Label(), v), Sh.Ids.var(Ck.Ids(), 0), St.Var0(), var0.eq(Unit{}))) : {As.Begin(n, more, Nat.add(71n, r)) == _ : Ln.Lane}
  %Equal.trans(Tt.Tail, As.Head(), Ck.start.count(), Tail.make(), {==}, Equal.trans(Tt.Tail, Ck.start.count(), Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), t1), Tail.make(), Equal.cong(Tt.Tail, Tt.Tail, t2 => Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), t2), Ck.first.A(), t1, {==}), {==})) : {As.Begin(n, more, Nat.add(71n, r)) == begin.of(n, more, r, Ck.Label(), _) : Ln.Lane}
  {==}

def made.eq(+n: U32, +more: List<&2, Sx.Val>, +b: U32, +code: List<&2, Sx.Ins>, +end: Sx.Term, +left: Nat) ->
  {Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, St.vals.Var0(), Ln.Vars{S.Made.vt(28n, Ck.First(), St.Input(n, more)), S.Made.nx(28n, Ck.First())}, Nil{}, b, code, end, None{}, left} ==
    F.Lane.at(Ck.Fix(n, n, more, As.Bare()), St.Vals(), St.Made(n, more), b, code, end, left) : Ln.Lane}:
  +t3 = S.Made.nx(28n, Ck.First())
  -t2 = S.Made.vt(28n, Ck.First(), St.Input(n, more))
  +f = Ck.Fix(n, n, more, As.Bare())
  -t1 = F.Lane.at(f, St.Vals(), St.Made(n, more), b, code, end, left)
  +fo : F.Fix = F.Fix{Ck.Code(), n, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), t3, n, more, As.Bare()}
  +em = Equal.trans(Mm.Self, F.Fix.me(f), F.Fix.me(fo), Mm.Self{n, 0n, Mm.Clock.new()},
    (%St.fix.open(n, n, more, As.Bare()) : {F.Fix.me(f) == F.Fix.me(_) : Mm.Self}; {==}),
    {==})
  +en = Equal.trans(U32, F.Fix.nx(f), F.Fix.nx(fo), t3,
    (%St.fix.open(n, n, more, As.Bare()) : {F.Fix.nx(f) == F.Fix.nx(_) : U32}; {==}),
    {==})
  (%em : {Ln.Lane{_, St.vals.Var0(), Ln.Vars{t2, t3}, Nil{}, b, code, end, None{}, left} == t1 : Ln.Lane}; %en : {Ln.Lane{F.Fix.me(f), St.vals.Var0(), Ln.Vars{t2, _}, Nil{}, b, code, end, None{}, left} == t1 : Ln.Lane}; %Equal.sym(F.Vals(), St.vals.Var0(), St.Vals(), Equal.trans(F.Vals(), St.vals.Var0(), S.Made.vals(28n, 92, Ck.First(), Tr.Tree.none{}), St.Vals(), Equal.cong(U32, F.Vals(), v => S.Made.vals(28n, v, Ck.First(), Tr.Tree.none{}), St.Var0(), 92, Tn.var0.is()), {==})) : {Ln.Lane{F.Fix.me(f), _, Ln.Vars{t2, F.Fix.nx(f)}, Nil{}, b, code, end, None{}, left} == t1 : Ln.Lane}; %Equal.sym(F.Vals(), t2, St.Made(n, more), {==}) : {Ln.Lane{F.Fix.me(f), St.Vals(), Ln.Vars{_, F.Fix.nx(f)}, Nil{}, b, code, end, None{}, left} == t1 : Ln.Lane}; {==})

def clear.open(+n: U32, +more: List<&2, Sx.Val>) -> {S.Cleared(S.Made.ss(28n, Ck.First()), St.Made(n, more)) == St.Clear(n, more) : F.Vals()}:
  {==}

# LAW: a lane whose number is not 0 ends within 71 steps
def quiet(+n: U32, +more: List<&2, Sx.Val>, +r: Nat, +h: K.Yes(As.Other(n))) -> Od.Quiet(71n, Ck.Code(), As.Begin(n, more, Nat.add(71n, r))):
  +t28 = Ck.Fix(n, n, more, As.Bare())
  +t27 = {{==} : {Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0()) == Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{St.Input(n, more), Ck.First()}, Nil{}, Ck.Label(), Tt.Vars.make(28n, St.Var0(), Tt.Vars.clear(28n, St.Var0(), Sh.Ids.const(Ck.Ids(), 0), Tail.code(Ck.Ids(), Ck.Label()))), Tail.end(Ck.Label()), None{}, Nat.add(28n, Nat.add(28n, 3n+Nat.add(12n, r)))} : Ln.Lane}}
  +t26 = St.input(n, n, more, As.Bare())
  +t25 = St.ready(n, n, more, As.Bare())
  +t21 = Sh.Ids.const(Ck.Ids(), 0)
  +t19 = S.Made.ss(28n, Ck.First())
  +t18: Sx.Val = Sx.Val.bool{As.Other(n)}
  +t17 = Tail.vals(St.Vals(), Ck.Label(), n, more)
  +t16: Sx.Opc = Sx.Opc.CompositeExtract{}
  +t15 = St.Made(n, more)
  +t14 = St.Input(n, more)
  +t29: Ln.Vars = Ln.Vars{S.Made.vt(28n, Ck.First(), t14), S.Made.nx(28n, Ck.First())}
  +t12 = Tail.end(Ck.Label())
  +t11 = St.zero(n, n, more, As.Bare())
  +t10 = Tail.code(Ck.Ids(), Ck.Label())
  +t8: Mm.Self = Mm.Self{n, 0n, Mm.Clock.new()}
  +t7 = S.Cleared(t19, t15)
  +t6 = As.Begin(n, more, Nat.add(71n, r))
  -t31 = As.Steps(59n, Ck.Code(), t6)
  +t3 = Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0())
  +t2 = St.Number(n, more)
  +t1 = St.Clear(n, more)
  -t9 = F.Lane.at(t28, t17, t1, Ck.Label(), Nil{}, t12, Nat.add(12n, r))
  %{{==} : {Nat.add(59n, 12n) == 71n : Nat}} : Od.Quiet(_, Ck.Code(), t6)
  As.skip(59n, 12n, Ck.Code(), t6, same.eq(59n, Ck.Code(), t6, t3, begin.eq(n, more, r), (+f = t28; -t32 = F.Has(f, St.Vals(), 12, Sp.Var(12, Tt.Ty.three())); +c = F.Fix.c(f); +z0 = t21; +tc = t10; +te = t12; +clr = Tt.Vars.clear(28n, St.Var0(), z0, tc); +p2 : Nat = 3n+Nat.add(12n, r); +p1 = Nat.add(28n, p2); +l0 : Ln.Lane = Ln.Lane{t8, Tr.Tree.none{}, Ln.Vars{t14, Ck.First()}, Nil{}, Ck.Label(), Tt.Vars.make(28n, St.Var0(), clr), te, None{}, Nat.add(28n, p1)}; +l28a : Ln.Lane = Ln.Lane{t8, St.vals.Var0(), t29, Nil{}, Ck.Label(), clr, te, None{}, p1}; +l28 = F.Lane.at(f, St.Vals(), t15, Ck.Label(), clr, te, p1); +l56a = F.Lane.at(f, St.Vals(), t7, Ck.Label(), tc, te, p2); +l56 = F.Lane.at(f, St.Vals(), t1, Ck.Label(), tc, te, p2); +h28 = Equal.trans(Ln.Lane, As.Steps(28n, c, l0), l28a, l28, steps.make(28n, t8, c, St.Var0(), Ck.First(), Tr.Tree.none{}, t14, Ck.Label(), clr, te, p1), made.eq(n, more, Ck.Label(), clr, te, p1)); +h56 = Equal.trans(Ln.Lane, As.Steps(28n, c, l28), l56a, l56, steps.clear.n(t19, 28n, Equal.sym(Nat, 28n, 28n, {==}), f, St.Var0(), z0, St.Vals(), t15, Ck.Label(), tc, te, p2, t11, t25), Equal.cong(F.Vals(), Ln.Lane, vt => F.Lane.at(f, St.Vals(), vt, Ck.Label(), tc, te, p2), t7, t1, clear.open(n, more))); same.eq(59n, Ck.Code(), t3, l0, t27, (%St.fix.c(n, n, more, As.Bare()) : As.Same(59n, _, l0); same.add(28n, 31n, c, l0, same.make(28n, t8, c, St.Var0(), Ck.First(), Tr.Tree.none{}, t14, Ck.Label(), clr, te, p1), same.eq(31n, c, As.Steps(28n, c, l0), l28, h28, same.add(28n, 3n, c, l28, (%Equal.sym(Nat, 28n, 28n, {==}) : As.Same(_, F.Fix.c(f), F.Lane.at(f, St.Vals(), t15, Ck.Label(), Tt.Vars.clear(_, St.Var0(), z0, tc), te, Nat.add(_, p2))); same.clear(t19, f, St.Var0(), z0, St.Vals(), t15, Ck.Label(), tc, te, p2, t11, t25)), same.eq(3n, c, As.Steps(28n, c, l28), l56, h56, (+l1 = U32.inc(Ck.Label()); +l2 = U32.inc(l1); +l3 = U32.inc(l2); +lc = U32.add(l3, 3); +z02 = t21; +i2 : Sx.Ins = Sx.Ins.pure{l2, Tt.Ty.word(), t16, [l1], [0]}; +i3 = Tt.Test.ins(l2, Ck.Ids(), lc); +end = t12; +t20 = F.Lane.at(f, St.Vals(), t1, Ck.Label(), [i2, i3], end, 2n+Nat.add(12n, r)); +v1 = Tr.Tree.set(Sx.Val, St.Vals(), l1, t2); +t4 = F.Lane.at(f, v1, t1, Ck.Label(), [i3], end, 1n+Nat.add(12n, r)); +t22 = Sp.values.one(t4, F.Fix.c(f), l1, t2, F.has.new(f, St.Vals(), l1, t2)); +v2 = Tr.Tree.set(Sx.Val, v1, l2, Sp.Lit(n)); +t5 = F.Lane.at(f, v2, t1, Ck.Label(), Nil{}, end, Nat.add(12n, r)); +v3 = Tr.Tree.set(Sx.Val, v2, lc, t18); +s0 = F.Lane.at(f, St.Vals(), t1, Ck.Label(), t10, end, 3n+Nat.add(12n, r)); +s1 = F.Lane.at(f, v1, t1, Ck.Label(), [i2, i3], end, 2n+Nat.add(12n, r)); +s2 = F.Lane.at(f, v2, t1, Ck.Label(), [i3], end, 1n+Nat.add(12n, r)); +s3 = F.Lane.at(f, v3, t1, Ck.Label(), Nil{}, end, Nat.add(12n, r)); +en0 = next.of(F.Fix.c(f), s0, s1, Sp.load.var(l1, Tt.Ty.three(), 12, 12, Tt.Ty.three(), t2, t20, F.Fix.c(f), As.Bare(), K.p2.fst(t32, K.Yes(U32.is_lt(12, F.Fix.n0(f))), t26), St.number(n, more))); +en1 = next.of(F.Fix.c(f), s1, s2, Sp.pure(l2, Tt.Ty.word(), t16, [l1], [0], t4, F.Fix.c(f), As.Bare(), [t2], Sp.Lit(n), t22, {==})); +hz2 = F.keep(f, v1, l2, Sp.Lit(n), z02, Sp.Lit(0), F.keep(f, St.Vals(), l1, t2, z02, Sp.Lit(0), t11, neq.one(Unit{})), neq.two(Unit{})); +t13 = Sp.values.two(t5, F.Fix.c(f), l2, z02, Sp.Lit(n), Sp.Lit(0), F.has.new(f, v1, l2, Sp.Lit(n)), hz2); +en2 = next.of(F.Fix.c(f), s2, s3, Sp.pure(lc, Tt.Ty.bool(), Sx.Opc.INotEqual{}, [l2, z02], Nil{}, t5, F.Fix.c(f), As.Bare(), [Sp.Lit(n), Sp.Lit(0)], t18, t13, {==})); (+bs => step.same(F.Fix.c(f), s0, s1, bs, en0, Sp.load.var(l1, Tt.Ty.three(), 12, 12, Tt.Ty.three(), t2, t20, F.Fix.c(f), bs, K.p2.fst(t32, K.Yes(U32.is_lt(12, F.Fix.n0(f))), t26), St.number(n, more))), same.eq(2n, F.Fix.c(f), As.Next(F.Fix.c(f), s0), s1, en0, (+bs => step.same(F.Fix.c(f), s1, s2, bs, en1, Sp.pure(l2, Tt.Ty.word(), t16, [l1], [0], t4, F.Fix.c(f), bs, [t2], Sp.Lit(n), t22, {==})), same.eq(1n, F.Fix.c(f), As.Next(F.Fix.c(f), s1), s2, en1, (+bs => step.same(F.Fix.c(f), s2, s3, bs, en2, Sp.pure(lc, Tt.Ty.bool(), Sx.Opc.INotEqual{}, [l2, z02], Nil{}, t5, F.Fix.c(f), bs, [Sp.Lit(n), Sp.Lit(0)], t18, t13, {==})), Unit{})))))))))))))), (%Equal.sym(Ln.Lane, t31, t9, Equal.trans(Ln.Lane, t31, As.Steps(59n, Ck.Code(), t3), t9, (%begin.eq(n, more, r) : {t31 == As.Steps(59n, Ck.Code(), _) : Ln.Lane}; {==}), (+f = t28; +c = F.Fix.c(f); +z0 = t21; +tc = t10; +te = t12; +clr = Tt.Vars.clear(28n, St.Var0(), z0, tc); +p2 : Nat = 3n+Nat.add(12n, r); +p1 = Nat.add(28n, p2); +l0 : Ln.Lane = Ln.Lane{t8, Tr.Tree.none{}, Ln.Vars{t14, Ck.First()}, Nil{}, Ck.Label(), Tt.Vars.make(28n, St.Var0(), clr), te, None{}, Nat.add(28n, p1)}; -t30 = As.Steps(59n, c, l0); +l28a : Ln.Lane = Ln.Lane{t8, St.vals.Var0(), t29, Nil{}, Ck.Label(), clr, te, None{}, p1}; +l28 = F.Lane.at(f, St.Vals(), t15, Ck.Label(), clr, te, p1); +l56a = F.Lane.at(f, St.Vals(), t7, Ck.Label(), tc, te, p2); +l56 = F.Lane.at(f, St.Vals(), t1, Ck.Label(), tc, te, p2); +l59 = F.Lane.at(f, t17, t1, Ck.Label(), Nil{}, te, Nat.add(12n, r)); +h28 = Equal.trans(Ln.Lane, As.Steps(28n, c, l0), l28a, l28, steps.make(28n, t8, c, St.Var0(), Ck.First(), Tr.Tree.none{}, t14, Ck.Label(), clr, te, p1), made.eq(n, more, Ck.Label(), clr, te, p1)); +h56 = Equal.trans(Ln.Lane, As.Steps(28n, c, l28), l56a, l56, steps.clear.n(t19, 28n, Equal.sym(Nat, 28n, 28n, {==}), f, St.Var0(), z0, St.Vals(), t15, Ck.Label(), tc, te, p2, t11, t25), Equal.cong(F.Vals(), Ln.Lane, vt => F.Lane.at(f, St.Vals(), vt, Ck.Label(), tc, te, p2), t7, t1, clear.open(n, more))); +h59 = {(+l1 = U32.inc(Ck.Label()); +l2 = U32.inc(l1); +l3 = U32.inc(l2); +lc = U32.add(l3, 3); +z02 = t21; +i2 : Sx.Ins = Sx.Ins.pure{l2, Tt.Ty.word(), t16, [l1], [0]}; +i3 = Tt.Test.ins(l2, Ck.Ids(), lc); +end = t12; +v1 = Tr.Tree.set(Sx.Val, St.Vals(), l1, t2); +t23 = F.Lane.at(f, v1, t1, Ck.Label(), [i3], end, 1n+Nat.add(12n, r)); +v2 = Tr.Tree.set(Sx.Val, v1, l2, Sp.Lit(n)); +t24 = F.Lane.at(f, v2, t1, Ck.Label(), Nil{}, end, Nat.add(12n, r)); +v3 = Tr.Tree.set(Sx.Val, v2, lc, t18); +s0 = F.Lane.at(f, St.Vals(), t1, Ck.Label(), t10, end, 3n+Nat.add(12n, r)); -t33 = As.Steps(2n, F.Fix.c(f), As.Next(F.Fix.c(f), s0)); +s1 = F.Lane.at(f, v1, t1, Ck.Label(), [i2, i3], end, 2n+Nat.add(12n, r)); +s2 = F.Lane.at(f, v2, t1, Ck.Label(), [i3], end, 1n+Nat.add(12n, r)); +s3 = F.Lane.at(f, v3, t1, Ck.Label(), Nil{}, end, Nat.add(12n, r)); +en0 = next.of(F.Fix.c(f), s0, s1, Sp.load.var(l1, Tt.Ty.three(), 12, 12, Tt.Ty.three(), t2, F.Lane.at(f, St.Vals(), t1, Ck.Label(), [i2, i3], end, 2n+Nat.add(12n, r)), F.Fix.c(f), As.Bare(), K.p2.fst(F.Has(f, St.Vals(), 12, Sp.Var(12, Tt.Ty.three())), K.Yes(U32.is_lt(12, F.Fix.n0(f))), t26), St.number(n, more))); +en1 = next.of(F.Fix.c(f), s1, s2, Sp.pure(l2, Tt.Ty.word(), t16, [l1], [0], t23, F.Fix.c(f), As.Bare(), [t2], Sp.Lit(n), Sp.values.one(t23, F.Fix.c(f), l1, t2, F.has.new(f, St.Vals(), l1, t2)), {==})); +hz2 = F.keep(f, v1, l2, Sp.Lit(n), z02, Sp.Lit(0), F.keep(f, St.Vals(), l1, t2, z02, Sp.Lit(0), t11, neq.one(Unit{})), neq.two(Unit{})); +en2 = next.of(F.Fix.c(f), s2, s3, Sp.pure(lc, Tt.Ty.bool(), Sx.Opc.INotEqual{}, [l2, z02], Nil{}, t24, F.Fix.c(f), As.Bare(), [Sp.Lit(n), Sp.Lit(0)], t18, Sp.values.two(t24, F.Fix.c(f), l2, z02, Sp.Lit(n), Sp.Lit(0), F.has.new(f, v1, l2, Sp.Lit(n)), hz2), {==})); (%en2 : {t33 == _ : Ln.Lane}; %en1 : {t33 == As.Steps(1n, F.Fix.c(f), _) : Ln.Lane}; Equal.cong(Ln.Lane, Ln.Lane, x3 => As.Steps(2n, F.Fix.c(f), x3), As.Next(F.Fix.c(f), s0), s1, en0))) : {As.Steps(3n, F.Fix.c(f), F.Lane.at(f, St.Vals(), t1, Ck.Label(), t10, t12, 3n+Nat.add(12n, r))) == F.Lane.at(f, t17, t1, Ck.Label(), Nil{}, t12, Nat.add(12n, r)) : Ln.Lane}}; Equal.trans(Ln.Lane, As.Steps(59n, Ck.Code(), t3), As.Steps(59n, Ck.Code(), l0), l59, Equal.cong(Ln.Lane, Ln.Lane, x => As.Steps(59n, Ck.Code(), x), t3, l0, t27), (%St.fix.c(n, n, more, As.Bare()) : {As.Steps(59n, _, l0) == l59 : Ln.Lane}; (%h59 : {t30 == _ : Ln.Lane}; %h56 : {t30 == As.Steps(3n, c, _) : Ln.Lane}; %steps.add(28n, 3n, c, l28) : {t30 == _ : Ln.Lane}; %h28 : {t30 == As.Steps(31n, c, _) : Ln.Lane}; steps.add(28n, 31n, c, l0))))))) : Od.Quiet(12n, Ck.Code(), _); rest(n, more, r, h)))
