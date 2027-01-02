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

def same.eq(+j: Nat, +c: Ln.Code, +l: Ln.Lane, +m: Ln.Lane, e: {l == m : Ln.Lane}, h: As.Same(j, c, m)) -> As.Same(j, c, l):
  %Equal.sym(Ln.Lane, l, m, e) : As.Same(j, c, _)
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

def Tail.end(+l: U32) -> Sx.Term:
  +l3 = U32.inc(U32.inc(U32.inc(l)))
  Sx.Term.cond{U32.add(l3, 3), U32.add(l3, 1), U32.add(l3, 2)}

def Tail.vals(+vals: F.Vals(), +l: U32, +n: U32, +more: List<&2, Sx.Val>) -> F.Vals():
  +l1 = U32.inc(l)
  +l2 = U32.inc(l1)
  +lc = U32.add(U32.inc(l2), 3)
  Tr.Tree.set(Sx.Val, Tr.Tree.set(Sx.Val, Tr.Tree.set(Sx.Val, vals, l1, St.Number(n, more)), l2, Sp.Lit(n)), lc, Sx.Val.bool{As.Other(n)})

def var0.is() -> {St.Var0() == 92 : U32}:
  {==}

def var0.eq(-u: Unit) -> {Sh.Ids.var(Ck.Ids(), 0) == St.Var0() : U32}:
  Equal.trans(U32, Sh.Ids.var(Ck.Ids(), 0), 92, St.Var0(),
    Equal.trans(U32, Sh.Ids.var(Ck.Ids(), 0), Sh.Ids.var(Ks.Ids0(), 0), 92,
      Equal.cong(Sh.Ids, U32, ids => Sh.Ids.var(ids, 0), Ck.Ids(), Ks.Ids0(), Ck.ids.is()),
      {==}),
    Equal.sym(U32, St.Var0(), 92, var0.is()))

def const.zero.is(-u: Unit) -> {Sh.Ids.const(Ck.Ids(), 0) == 18 : U32}:
  Equal.trans(U32, Sh.Ids.const(Ck.Ids(), 0), Sh.Ids.const(Ks.Ids0(), 0), 18,
    Equal.cong(Sh.Ids, U32, ids => Sh.Ids.const(ids, 0), Ck.Ids(), Ks.Ids0(), Ck.ids.is()),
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
    Equal.cong(F.Fix, Sh.Ids, x => F.Fix.ids(x), f, fo, St.fix.open(n, n, more, As.Bare())),
    {==})

def u32.map(-f: U32 -> U32, +x: U32, +x0: U32, +y0: U32, ex: {x == x0 : U32}, ey: {f(x0) == y0 : U32}) ->
  {f(x) == y0 : U32}:
  Equal.trans(U32, f(x), f(x0), y0, Equal.cong(U32, U32, f, x, x0, ex), ey)

def ss.open() -> {S.Made.ss(28n, Ck.First()) == Con{Ck.First(), S.Made.ss(27n, U32.inc(Ck.First()))} : List<&2, U32>}:
  {==}

def slot0.of(+ss: List<&2, U32>, +s: U32, +sr: List<&2, U32>, +zs: List<&2, U32>, +v: U32, +zr: List<&2, U32>, +vt: F.Vals(),
  es: {ss == Con{s, sr} : List<&2, U32>}, ez: {zs == Con{v, zr} : List<&2, U32>}, h: E.Slots(ss, zs, vt)) ->
  {Tr.Tree.get(Sx.Val, vt, s) == Some{Sp.Lit(v)} : Maybe<&2, Sx.Val>}:
  {\{Tuple: a => _ => a; \{}} : @h2: E.Slots(Con{s, sr}, Con{v, zr}, vt) -> {Tr.Tree.get(Sx.Val, vt, s) == Some{Sp.Lit(v)} : Maybe<&2, Sx.Val>}}((%es : E.Slots(_, Con{v, zr}, vt); %ez : E.Slots(ss, _, vt); h))

def h0.is() -> {Tt.Code.next(If.no(Ck.A(Ma.Machine.shader())), U32.add(U32.inc(U32.inc(U32.inc(Ck.Label()))), 4)) == 155 : U32}:
  +ae = If.no(Ck.A(Ma.Machine.shader()))
  +sa : Sh.Code = Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ae, Sh.Code.end{}}
  +h0 = Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(Ck.Label()))), 4))
  +el1 = u32.map(x => U32.inc(x), Ck.Label(), 120, 121, Ck.label.is(), {==})
  Equal.trans(U32, h0, Tt.Code.next(sa, U32.inc(Ck.Label())), 155,
    Equal.sym(U32, Tt.Code.next(sa, U32.inc(Ck.Label())), h0, {==}),
    Equal.trans(U32, Tt.Code.next(sa, U32.inc(Ck.Label())), Tt.Code.next(Ck.A(Ma.Machine.shader()), U32.inc(Ck.Label())), 155,
      Equal.cong(Sh.Code, U32, x => Tt.Code.next(x, U32.inc(Ck.Label())), sa, Ck.A(Ma.Machine.shader()), Equal.sym(Sh.Code, Ck.A(Ma.Machine.shader()), sa, a.is())),
      u32.map(x => Tt.Code.next(Ck.A(Ma.Machine.shader()), x), U32.inc(Ck.Label()), 121, 155, el1, {==})))

def neq.u32(+a: U32, +a0: U32, +b: U32, +b0: U32, ea: {a == a0 : U32}, eb: {b == b0 : U32}, e: {U32.is_eq(a0, b0) == False{} : Bool}) ->
  {U32.is_eq(a, b) == False{} : Bool}:
  Equal.trans(Bool, U32.is_eq(a, b), U32.is_eq(a0, b), False{},
    Equal.cong(U32, Bool, x => U32.is_eq(x, b), a, a0, ea),
    Equal.trans(Bool, U32.is_eq(a0, b), U32.is_eq(a0, b0), False{},
      Equal.cong(U32, Bool, y => U32.is_eq(a0, y), b, b0, eb), e))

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
  +ids2 = F.Fix.ids(f)
  +l1 = U32.inc(l)
  +l2 = U32.inc(l1)
  +la = U32.inc(l2)
  +lc = U32.add(la, 3)
  +h02 = Tt.Code.next(ae, U32.add(la, 4))
  +hl = U32.add(h02, 4)
  +hy = U32.inc(hl)
  +nb = U32.inc(hy)
  +nc2 = Tt.Code.next(sb, nb)
  +n1 = U32.inc(nc2)
  +lz = U32.inc(n1)
  +zc = U32.add(lz, 3)
  +v0 = Sh.Ids.var(ids2, 0)
  +z0 = Sh.Ids.const(ids2, 0)
  +zt = {(+n12 = U32.inc(nc2); +lz2 = U32.inc(n12); Tt.Tail{[Sx.Ins.load{nc2, Tt.Ty.three(), 12, False{}}, Sx.Ins.pure{n12, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [nc2], [0]}, Tt.Test.ins(n12, ids2, U32.add(lz2, 3))], Sx.Merge.selection{lz2}, Sx.Term.cond{U32.add(lz2, 3), U32.add(lz2, 1), U32.add(lz2, 2)}}) : Tt.Tail}
  +r5 = Tt.Code.blocks(Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ze, Sh.Code.end{}}, ids2, nc2, 0, 0, Tt.Tail.leave(), Nil{})
  +r4 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(h02, 3), zt), r5}
  +r3 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(h02, 2), Tt.Tail.goto(h02)), r4}
  +tb = Tt.Code.body(sb, ids2, nb, Tt.Tail.goto(U32.add(h02, 2)))
  +r2 = Tt.Code.blocks(sb, ids2, nb, 0, 0, Tt.Tail.goto(U32.add(h02, 2)), r3)
  +r1 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(h02, 1), tb), r2}
  +lp : List<&2, Sx.Block> = Con{Tt.Tail.block(h02, Lo.Head(Sh.Exp.var{0}, ids2, h02)), r1}
  +ra3 : List<&2, Sx.Block> = Con{Tt.Tail.block(la, Tt.Tail.goto(h02)), lp}
  +ra2 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(la, 2), Tt.Code.body(ae, ids2, U32.add(la, 4), Tt.Tail.goto(la))), Tt.Code.blocks(ae, ids2, U32.add(la, 4), 0, 0, Tt.Tail.goto(la), ra3)}
  +b1 = C.placed.head(f, U32.add(la, 1), Tt.Tail.goto(la), ra2, (%ea : C.Placed(S.Shader.rest(_, Sh.Exp.var{0}, sb, Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ze, Sh.Code.end{}}, F.Fix.ids(f), l), f); %et : C.Placed(S.Shader.rest(sa, _, sb, Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ze, Sh.Code.end{}}, F.Fix.ids(f), l), f); %ec : C.Placed(S.Shader.rest(sa, st, sb, _, F.Fix.ids(f), l), f); pl))
  +pa3 = C.placed.rest(ae, f, U32.add(la, 4), 0, 0, Tt.Tail.goto(la), ra3, C.placed.next(f, Tt.Tail.block(U32.add(la, 2), Tt.Code.body(ae, ids2, U32.add(la, 4), Tt.Tail.goto(la))), Tt.Code.blocks(ae, ids2, U32.add(la, 4), 0, 0, Tt.Tail.goto(la), ra3), C.placed.next(f, Tt.Tail.block(U32.add(la, 1), Tt.Tail.goto(la)), ra2, (%ea : C.Placed(S.Shader.rest(_, Sh.Exp.var{0}, sb, Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ze, Sh.Code.end{}}, F.Fix.ids(f), l), f); %et : C.Placed(S.Shader.rest(sa, _, sb, Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ze, Sh.Code.end{}}, F.Fix.ids(f), l), f); %ec : C.Placed(S.Shader.rest(sa, st, sb, _, F.Fix.ids(f), l), f); pl))))
  +b2 = C.placed.head(f, la, Tt.Tail.goto(h02), lp, pa3)
  +plp = C.placed.next(f, Tt.Tail.block(la, Tt.Tail.goto(h02)), lp, pa3)
  +b3 = C.placed.head(f, h02, Lo.Head(Sh.Exp.var{0}, ids2, h02), r1, plp)
  +pr4 = C.placed.next(f, Tt.Tail.block(U32.add(h02, 2), Tt.Tail.goto(h02)), r4, C.placed.rest(sb, f, nb, 0, 0, Tt.Tail.goto(U32.add(h02, 2)), r3, C.placed.next(f, Tt.Tail.block(U32.add(h02, 1), tb), r2, C.placed.next(f, Tt.Tail.block(h02, Lo.Head(Sh.Exp.var{0}, ids2, h02)), r1, plp))))
  +b4 = C.placed.head(f, U32.add(h02, 3), zt, r5, pr4)
  +pr5 = C.placed.next(f, Tt.Tail.block(U32.add(h02, 3), zt), r5, pr4)
  +rz3 : List<&2, Sx.Block> = Con{Tt.Tail.block(lz, Tt.Tail.leave()), Nil{}}
  +rz2 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(lz, 2), Tt.Code.body(ze, ids2, U32.add(lz, 4), Tt.Tail.goto(lz))), Tt.Code.blocks(ze, ids2, U32.add(lz, 4), 0, 0, Tt.Tail.goto(lz), rz3)}
  +b5 = C.placed.head(f, U32.add(lz, 1), Tt.Tail.goto(lz), rz2, pr5)
  +pz3 = C.placed.rest(ze, f, U32.add(lz, 4), 0, 0, Tt.Tail.goto(lz), rz3, C.placed.next(f, Tt.Tail.block(U32.add(lz, 2), Tt.Code.body(ze, ids2, U32.add(lz, 4), Tt.Tail.goto(lz))), Tt.Code.blocks(ze, ids2, U32.add(lz, 4), 0, 0, Tt.Tail.goto(lz), rz3), C.placed.next(f, Tt.Tail.block(U32.add(lz, 1), Tt.Tail.goto(lz)), rz2, pr5)))
  +b6 = C.placed.head(f, lz, Tt.Tail.leave(), Nil{}, pz3)
  +vs1 = Tr.Tree.set(Sx.Val, vals, l1, St.Number(n, more))
  +vs2 = Tr.Tree.set(Sx.Val, vs1, l2, Sp.Lit(n))
  +vs59 = Tr.Tree.set(Sx.Val, vs2, lc, Sx.Val.bool{As.Other(n)})
  +vs63 = Tr.Tree.set(Sx.Val, vs59, hl, Sp.Lit(0))
  +vs64 = Tr.Tree.set(Sx.Val, vs63, hy, Sx.Val.bool{False{}})
  +vs66 = Tr.Tree.set(Sx.Val, vs64, nc2, St.Number(n, more))
  +vs67 = Tr.Tree.set(Sx.Val, vs66, n1, Sp.Lit(n))
  +vs68 = Tr.Tree.set(Sx.Val, vs67, zc, Sx.Val.bool{As.Other(n)})
  +hv0_59 = F.keep(f, vs2, lc, Sx.Val.bool{As.Other(n)}, v0, Sp.Var(Ck.First(), Tt.Ty.word()), F.keep(f, vs1, l2, Sp.Lit(n), v0, Sp.Var(Ck.First(), Tt.Ty.word()), F.keep(f, vals, l1, St.Number(n, more), v0, Sp.Var(Ck.First(), Tt.Ty.word()), hv0, neq.u32(Sh.Ids.var(ids, 0), 92, U32.inc(l), 121, ev0, el1, {==})), neq.u32(Sh.Ids.var(ids, 0), 92, U32.inc(U32.inc(l)), 122, ev0, el2, {==})), neq.u32(Sh.Ids.var(ids, 0), 92, U32.add(U32.inc(U32.inc(U32.inc(l))), 3), 126, ev0, elc, {==}))
  +hz59 = F.keep(f, vs2, lc, Sx.Val.bool{As.Other(n)}, z0, Sp.Lit(0), F.keep(f, vs1, l2, Sp.Lit(n), z0, Sp.Lit(0), F.keep(f, vals, l1, St.Number(n, more), z0, Sp.Lit(0), hz, neq.u32(Sh.Ids.const(ids, 0), 18, U32.inc(l), 121, ez0, el1, {==})), neq.u32(Sh.Ids.const(ids, 0), 18, U32.inc(U32.inc(l)), 122, ez0, el2, {==})), neq.u32(Sh.Ids.const(ids, 0), 18, U32.add(U32.inc(U32.inc(U32.inc(l))), 3), 126, ez0, elc, {==}))
  +hz63 = F.keep(f, vs59, hl, Sp.Lit(0), z0, Sp.Lit(0), hz59, neq.u32(Sh.Ids.const(ids, 0), 18, U32.add(h0, 4), 159, ez0, ehl, {==}))
  +hz64 = F.keep(f, vs63, hy, Sx.Val.bool{False{}}, z0, Sp.Lit(0), hz63, neq.u32(Sh.Ids.const(ids, 0), 18, U32.inc(U32.add(h0, 4)), 160, ez0, ehy, {==}))
  +hz67 = F.keep(f, vs66, n1, Sp.Lit(n), z0, Sp.Lit(0), F.keep(f, vs64, nc2, St.Number(n, more), z0, Sp.Lit(0), hz64, neq.u32(Sh.Ids.const(ids, 0), 18, nc, 2706, ez0, enc, {==})), neq.u32(Sh.Ids.const(ids, 0), 18, U32.inc(nc), 2707, ez0, en1, {==}))
  +hi64 = F.keep(f, vs63, hy, Sx.Val.bool{False{}}, 12, Sp.Var(12, Tt.Ty.three()), F.keep(f, vs59, hl, Sp.Lit(0), 12, Sp.Var(12, Tt.Ty.three()), F.keep(f, vs2, lc, Sx.Val.bool{As.Other(n)}, 12, Sp.Var(12, Tt.Ty.three()), F.keep(f, vs1, l2, Sp.Lit(n), 12, Sp.Var(12, Tt.Ty.three()), F.keep(f, vals, l1, St.Number(n, more), 12, Sp.Var(12, Tt.Ty.three()), hi, neq.u32(12, 12, U32.inc(l), 121, {==}, el1, {==})), neq.u32(12, 12, U32.inc(U32.inc(l)), 122, {==}, el2, {==})), neq.u32(12, 12, U32.add(U32.inc(U32.inc(U32.inc(l))), 3), 126, {==}, elc, {==})), neq.u32(12, 12, U32.add(h0, 4), 159, {==}, ehl, {==})), neq.u32(12, 12, U32.inc(U32.add(h0, 4)), 160, {==}, ehy, {==}))
  +le64 : Sx.Term = Sx.Term.cond{hy, U32.add(h02, 1), U32.add(h02, 3)}
  +ze68 : Sx.Term = Sx.Term.cond{zc, U32.add(lz, 1), U32.add(lz, 2)}
  +zi2 : Sx.Ins = Sx.Ins.pure{n1, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [nc2], [0]}
  +zi3 = Tt.Test.ins(n1, ids2, zc)
  quiet.cond(11n, f, vs59, vt, l, lc, U32.add(la, 1), U32.add(la, 2), True{}, Tt.Tail.goto(la), Nat.add(11n, r), (%ho : F.Has(f, vs59, lc, Sx.Val.bool{_}); F.has.new(f, vs2, lc, Sx.Val.bool{As.Other(n)})), b1, quiet.goto(10n, f, vs59, vt, U32.add(la, 1), la, Tt.Tail.goto(h02), Nat.add(10n, r), b2, quiet.goto(9n, f, vs59, vt, la, h02, Lo.Head(Sh.Exp.var{0}, ids2, h02), Nat.add(9n, r), b3, quiet.load(8n, f, vs59, vt, h02, hl, Tt.Ty.word(), v0, Ck.First(), Tt.Ty.word(), Sp.Lit(0), [Tt.Test.ins(hl, ids2, hy)], le64, Nat.add(8n, r), hv0_59, hs0, quiet.pure(7n, f, vs63, vt, h02, hy, Tt.Ty.bool(), Sx.Opc.INotEqual{}, [hl, z0], Nil{}, Nil{}, le64, Nat.add(7n, r), [Sp.Lit(0), Sp.Lit(0)], Sx.Val.bool{False{}}, Sp.values.two(F.Lane.at(f, vs63, vt, h02, Nil{}, le64, Nat.add(7n, r)), F.Fix.c(f), hl, z0, Sp.Lit(0), Sp.Lit(0), F.has.new(f, vs59, hl, Sp.Lit(0)), hz63), {==}, quiet.cond(6n, f, vs64, vt, h02, hy, U32.add(h02, 1), U32.add(h02, 3), False{}, zt, Nat.add(6n, r), F.has.new(f, vs63, hy, Sx.Val.bool{False{}}), b4, quiet.load(5n, f, vs64, vt, U32.add(h02, 3), nc2, Tt.Ty.three(), 12, 12, Tt.Ty.three(), St.Number(n, more), [zi2, zi3], ze68, Nat.add(5n, r), hi64, hn, quiet.pure(4n, f, vs66, vt, U32.add(h02, 3), n1, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [nc2], [0], [zi3], ze68, Nat.add(4n, r), [St.Number(n, more)], Sp.Lit(n), Sp.values.one(F.Lane.at(f, vs66, vt, U32.add(h02, 3), [zi3], ze68, Nat.add(4n, r)), F.Fix.c(f), nc2, St.Number(n, more), F.has.new(f, vs64, nc2, St.Number(n, more))), {==}, quiet.pure(3n, f, vs67, vt, U32.add(h02, 3), zc, Tt.Ty.bool(), Sx.Opc.INotEqual{}, [n1, z0], Nil{}, Nil{}, ze68, Nat.add(3n, r), [Sp.Lit(n), Sp.Lit(0)], Sx.Val.bool{As.Other(n)}, Sp.values.two(F.Lane.at(f, vs67, vt, U32.add(h02, 3), Nil{}, ze68, Nat.add(3n, r)), F.Fix.c(f), n1, z0, Sp.Lit(n), Sp.Lit(0), F.has.new(f, vs66, n1, Sp.Lit(n)), hz67), {==}, quiet.cond(2n, f, vs68, vt, U32.add(h02, 3), zc, U32.add(lz, 1), U32.add(lz, 2), True{}, Tt.Tail.goto(lz), Nat.add(2n, r), (%ho : F.Has(f, vs68, zc, Sx.Val.bool{_}); F.has.new(f, vs67, zc, Sx.Val.bool{As.Other(n)})), b5, quiet.goto(1n, f, vs68, vt, U32.add(lz, 1), lz, Tt.Tail.leave(), Nat.add(1n, r), b6, +bs => {==})))))))))))

def rest(+n: U32, +more: List<&2, Sx.Val>, +r: Nat, +ho: As.Yes(As.Other(n))) ->
  Od.Quiet(12n, Ck.Code(), F.Lane.at(Ck.Fix(n, n, more, As.Bare()), Tail.vals(St.Vals(), Ck.Label(), n, more), St.Clear(n, more), Ck.Label(), Nil{}, Tail.end(Ck.Label()), Nat.add(12n, r))):
  +f = Ck.Fix(n, n, more, As.Bare())
  %St.fix.c(n, n, more, As.Bare()) : Od.Quiet(12n, _, F.Lane.at(f, Tail.vals(St.Vals(), Ck.Label(), n, more), St.Clear(n, more), Ck.Label(), Nil{}, Tail.end(Ck.Label()), Nat.add(12n, r)))
  rest.run(f, Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), If.no(Ck.A(Ma.Machine.shader())), If.no(Ck.Z(Ma.Machine.shader())), Ck.Label(), St.Vals(), St.Clear(n, more), n, more, r, ho, a.is(), {==}, {==}, Tn.placed(n, n, more, As.Bare()), {\{Tuple: \{Tuple: a => _ => _ => a; \{}}; \{}} : @h2: F.Vars(Con{Ck.First(), S.Made.ss(27n, U32.inc(Ck.First()))}, 0, f, St.Vals()) -> F.Has(f, St.Vals(), Sh.Ids.var(F.Fix.ids(f), 0), Sp.Var(Ck.First(), Tt.Ty.word()))}((%ss.open() : F.Vars(_, 0, f, St.Vals()); St.vars(n, n, more, As.Bare()))), slot0.of(S.Made.ss(28n, Ck.First()), Ck.First(), S.Made.ss(27n, U32.inc(Ck.First())), S.Zeros(28n), 0, S.Zeros(27n), St.Clear(n, more), ss.open(), {==}, St.slots(n, more)), (%Equal.sym(Sh.Ids, F.Fix.ids(f), Ck.Ids(), fix.ids(n, more)) : F.Has(f, St.Vals(), Sh.Ids.const(_, 0), Sp.Lit(0)); St.zero(n, n, more, As.Bare())), K.p2.fst(F.Has(f, St.Vals(), 12, Sp.Var(12, Tt.Ty.three())), F.Yes(U32.is_lt(12, F.Fix.n0(f))), St.input(n, n, more, As.Bare())), St.number(n, more), Ck.label.is(), h0.is(), (+h0 = Tt.Code.next(If.no(Ck.A(Ma.Machine.shader())), U32.add(U32.inc(U32.inc(U32.inc(Ck.Label()))), 4)); +nb = U32.inc(U32.inc(U32.add(h0, 4))); +enb = u32.map(x => U32.inc(U32.inc(U32.add(x, 4))), h0, 155, 161, h0.is(), {==}); u32.map(x => Tt.Code.next(Ck.B(Ma.Machine.shader()), x), nb, 161, 2706, enb, {==})), (+ids = F.Fix.ids(Ck.Fix(n, n, more, As.Bare())); Equal.trans(U32, Sh.Ids.var(ids, 0), Sh.Ids.var(Ck.Ids(), 0), 92, Equal.cong(Sh.Ids, U32, x2 => Sh.Ids.var(x2, 0), ids, Ck.Ids(), fix.ids(n, more)), Equal.trans(U32, Sh.Ids.var(Ck.Ids(), 0), St.Var0(), 92, var0.eq(Unit{}), var0.is()))), (+ids2 = F.Fix.ids(Ck.Fix(n, n, more, As.Bare())); Equal.trans(U32, Sh.Ids.const(ids2, 0), Sh.Ids.const(Ck.Ids(), 0), 18, Equal.cong(Sh.Ids, U32, x3 => Sh.Ids.const(x3, 0), ids2, Ck.Ids(), fix.ids(n, more)), const.zero.is(Unit{}))))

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

def Tail.code(+ids: Sh.Ids, +l: U32) -> List<&2, Sx.Ins>:
  +l1 = U32.inc(l)
  +l2 = U32.inc(l1)
  +l3 = U32.inc(l2)
  [Sx.Ins.load{l1, Tt.Ty.three(), 12, False{}},
   Sx.Ins.pure{l2, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [l1], [0]},
   Tt.Test.ins(l2, ids, U32.add(l3, 3))]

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

def begin.eq(+n: U32, +more: List<&2, Sx.Val>, +r: Nat) -> {As.Begin(n, more, Nat.add(71n, r)) == Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0()) : Ln.Lane}:
  +ht : Tt.Tail = Tt.Tail{Tt.Vars.make(28n, Sh.Ids.var(Ck.Ids(), 0), Tt.Vars.clear(28n, Sh.Ids.var(Ck.Ids(), 0), Sh.Ids.const(Ck.Ids(), 0), Tail.code(Ck.Ids(), Ck.Label()))), Sx.Merge.selection{U32.inc(U32.inc(U32.inc(Ck.Label())))}, Tail.end(Ck.Label())}
  Equal.trans(Ln.Lane, As.Begin(n, more, Nat.add(71n, r)), begin.of(n, more, r, Ck.Label(), As.Head()), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0()),
    {==},
    Equal.trans(Ln.Lane, begin.of(n, more, r, Ck.Label(), As.Head()), begin.of(n, more, r, Ck.Label(), ht), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0()),
      Equal.cong(Tt.Tail, Ln.Lane, t => begin.of(n, more, r, Ck.Label(), t), As.Head(), ht, Equal.trans(Tt.Tail, As.Head(), Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label())), Tt.Tail{Tt.Vars.make(28n, Sh.Ids.var(Ck.Ids(), 0), Tt.Vars.clear(28n, Sh.Ids.var(Ck.Ids(), 0), Sh.Ids.const(Ck.Ids(), 0), Tail.code(Ck.Ids(), Ck.Label()))), Sx.Merge.selection{U32.inc(U32.inc(U32.inc(Ck.Label())))}, Tail.end(Ck.Label())}, {==}, Equal.trans(Tt.Tail, Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label())), Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), Tt.Tail{Tail.code(Ck.Ids(), Ck.Label()), Sx.Merge.selection{U32.inc(U32.inc(U32.inc(Ck.Label())))}, Tail.end(Ck.Label())}), Tt.Tail{Tt.Vars.make(28n, Sh.Ids.var(Ck.Ids(), 0), Tt.Vars.clear(28n, Sh.Ids.var(Ck.Ids(), 0), Sh.Ids.const(Ck.Ids(), 0), Tail.code(Ck.Ids(), Ck.Label()))), Sx.Merge.selection{U32.inc(U32.inc(U32.inc(Ck.Label())))}, Tail.end(Ck.Label())}, Equal.cong(Tt.Tail, Tt.Tail, t2 => Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), t2), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label()), Tt.Tail{Tail.code(Ck.Ids(), Ck.Label()), Sx.Merge.selection{U32.inc(U32.inc(U32.inc(Ck.Label())))}, Tail.end(Ck.Label())}, {==}), {==}))),
      Equal.trans(Ln.Lane, begin.of(n, more, r, Ck.Label(), ht), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), Sh.Ids.var(Ck.Ids(), 0)), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0()),
        {==},
        Equal.cong(U32, Ln.Lane, v => Begin.at(n, more, r, Ck.Ids(), Ck.Label(), v), Sh.Ids.var(Ck.Ids(), 0), St.Var0(), var0.eq(Unit{})))))

def count.ss(-u: Unit) -> {S.Count(S.Made.ss(28n, Ck.First())) == 28n : Nat}:
  {==}

def made.eq(+n: U32, +more: List<&2, Sx.Val>, +b: U32, +code: List<&2, Sx.Ins>, +end: Sx.Term, +left: Nat) ->
  {Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, S.Made.vals(28n, St.Var0(), Ck.First(), Tr.Tree.none{}), Ln.Vars{S.Made.vt(28n, Ck.First(), St.Input(n, more)), S.Made.nx(28n, Ck.First())}, Nil{}, b, code, end, None{}, left} ==
    F.Lane.at(Ck.Fix(n, n, more, As.Bare()), St.Vals(), St.Made(n, more), b, code, end, left) : Ln.Lane}:
  +f = Ck.Fix(n, n, more, As.Bare())
  +fo : F.Fix = F.Fix{Ck.Code(), n, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), n, more, As.Bare()}
  +em = Equal.trans(Mm.Self, F.Fix.me(f), F.Fix.me(fo), Mm.Self{n, 0n, Mm.Clock.new()},
    Equal.cong(F.Fix, Mm.Self, x => F.Fix.me(x), f, fo, St.fix.open(n, n, more, As.Bare())),
    {==})
  +en = Equal.trans(U32, F.Fix.nx(f), F.Fix.nx(fo), S.Made.nx(28n, Ck.First()),
    Equal.cong(F.Fix, U32, x => F.Fix.nx(x), f, fo, St.fix.open(n, n, more, As.Bare())),
    {==})
  (%em : {Ln.Lane{_, S.Made.vals(28n, St.Var0(), Ck.First(), Tr.Tree.none{}), Ln.Vars{S.Made.vt(28n, Ck.First(), St.Input(n, more)), S.Made.nx(28n, Ck.First())}, Nil{}, b, code, end, None{}, left} == F.Lane.at(f, St.Vals(), St.Made(n, more), b, code, end, left) : Ln.Lane}; %en : {Ln.Lane{F.Fix.me(f), S.Made.vals(28n, St.Var0(), Ck.First(), Tr.Tree.none{}), Ln.Vars{S.Made.vt(28n, Ck.First(), St.Input(n, more)), _}, Nil{}, b, code, end, None{}, left} == F.Lane.at(f, St.Vals(), St.Made(n, more), b, code, end, left) : Ln.Lane}; %Equal.sym(F.Vals(), S.Made.vals(28n, St.Var0(), Ck.First(), Tr.Tree.none{}), St.Vals(), Equal.trans(F.Vals(), S.Made.vals(28n, St.Var0(), Ck.First(), Tr.Tree.none{}), S.Made.vals(28n, 92, Ck.First(), Tr.Tree.none{}), St.Vals(), Equal.cong(U32, F.Vals(), v => S.Made.vals(28n, v, Ck.First(), Tr.Tree.none{}), St.Var0(), 92, var0.is()), {==})) : {Ln.Lane{F.Fix.me(f), _, Ln.Vars{S.Made.vt(28n, Ck.First(), St.Input(n, more)), F.Fix.nx(f)}, Nil{}, b, code, end, None{}, left} == F.Lane.at(f, St.Vals(), St.Made(n, more), b, code, end, left) : Ln.Lane}; %Equal.sym(F.Vals(), S.Made.vt(28n, Ck.First(), St.Input(n, more)), St.Made(n, more), {==}) : {Ln.Lane{F.Fix.me(f), St.Vals(), Ln.Vars{_, F.Fix.nx(f)}, Nil{}, b, code, end, None{}, left} == F.Lane.at(f, St.Vals(), St.Made(n, more), b, code, end, left) : Ln.Lane}; {==})

def clear.open(+n: U32, +more: List<&2, Sx.Val>) -> {S.Cleared(S.Made.ss(28n, Ck.First()), St.Made(n, more)) == St.Clear(n, more) : F.Vals()}:
  {==}

def begin.at.open(+n: U32, +more: List<&2, Sx.Val>, +r: Nat, +ids: Sh.Ids, +l: U32, +v0: U32) ->
  {Begin.at(n, more, r, ids, l, v0) ==
    Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{St.Input(n, more), Ck.First()}, Nil{}, l,
      Tt.Vars.make(28n, v0, Tt.Vars.clear(28n, v0, Sh.Ids.const(ids, 0), Tail.code(ids, l))),
      Tail.end(l), None{}, Nat.add(28n, Nat.add(28n, 3n+Nat.add(12n, r)))} : Ln.Lane}:
  {==}

def first(+n: U32, +more: List<&2, Sx.Val>, +r: Nat) -> As.Same(59n, Ck.Code(), As.Begin(n, more, Nat.add(71n, r))):
  same.eq(59n, Ck.Code(), As.Begin(n, more, Nat.add(71n, r)), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0()), begin.eq(n, more, r), (+f = Ck.Fix(n, n, more, As.Bare()); +c = F.Fix.c(f); +z0 = Sh.Ids.const(Ck.Ids(), 0); +tc = Tail.code(Ck.Ids(), Ck.Label()); +te = Tail.end(Ck.Label()); +clr = Tt.Vars.clear(28n, St.Var0(), z0, tc); +p2 : Nat = 3n+Nat.add(12n, r); +p1 = Nat.add(28n, p2); +l0 : Ln.Lane = Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{St.Input(n, more), Ck.First()}, Nil{}, Ck.Label(), Tt.Vars.make(28n, St.Var0(), clr), te, None{}, Nat.add(28n, p1)}; +l28a : Ln.Lane = Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, S.Made.vals(28n, St.Var0(), Ck.First(), Tr.Tree.none{}), Ln.Vars{S.Made.vt(28n, Ck.First(), St.Input(n, more)), S.Made.nx(28n, Ck.First())}, Nil{}, Ck.Label(), clr, te, None{}, p1}; +l28 = F.Lane.at(f, St.Vals(), St.Made(n, more), Ck.Label(), clr, te, p1); +l56a = F.Lane.at(f, St.Vals(), S.Cleared(S.Made.ss(28n, Ck.First()), St.Made(n, more)), Ck.Label(), tc, te, p2); +l56 = F.Lane.at(f, St.Vals(), St.Clear(n, more), Ck.Label(), tc, te, p2); +h28 = Equal.trans(Ln.Lane, As.Steps(28n, c, l0), l28a, l28, steps.make(28n, Mm.Self{n, 0n, Mm.Clock.new()}, c, St.Var0(), Ck.First(), Tr.Tree.none{}, St.Input(n, more), Ck.Label(), clr, te, p1), made.eq(n, more, Ck.Label(), clr, te, p1)); +h56 = Equal.trans(Ln.Lane, As.Steps(28n, c, l28), l56a, l56, steps.clear.n(S.Made.ss(28n, Ck.First()), 28n, count.ss(Unit{}), f, St.Var0(), z0, St.Vals(), St.Made(n, more), Ck.Label(), tc, te, p2, St.zero(n, n, more, As.Bare()), St.ready(n, n, more, As.Bare())), Equal.cong(F.Vals(), Ln.Lane, vt => F.Lane.at(f, St.Vals(), vt, Ck.Label(), tc, te, p2), S.Cleared(S.Made.ss(28n, Ck.First()), St.Made(n, more)), St.Clear(n, more), clear.open(n, more))); same.eq(59n, Ck.Code(), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0()), l0, begin.at.open(n, more, r, Ck.Ids(), Ck.Label(), St.Var0()), (%St.fix.c(n, n, more, As.Bare()) : As.Same(59n, _, l0); same.add(28n, 31n, c, l0, same.make(28n, Mm.Self{n, 0n, Mm.Clock.new()}, c, St.Var0(), Ck.First(), Tr.Tree.none{}, St.Input(n, more), Ck.Label(), clr, te, p1), same.eq(31n, c, As.Steps(28n, c, l0), l28, h28, same.add(28n, 3n, c, l28, (%count.ss(Unit{}) : As.Same(_, F.Fix.c(f), F.Lane.at(f, St.Vals(), St.Made(n, more), Ck.Label(), Tt.Vars.clear(_, St.Var0(), z0, tc), te, Nat.add(_, p2))); same.clear(S.Made.ss(28n, Ck.First()), f, St.Var0(), z0, St.Vals(), St.Made(n, more), Ck.Label(), tc, te, p2, St.zero(n, n, more, As.Bare()), St.ready(n, n, more, As.Bare()))), same.eq(3n, c, As.Steps(28n, c, l28), l56, h56, (+l1 = U32.inc(Ck.Label()); +l2 = U32.inc(l1); +l3 = U32.inc(l2); +lc = U32.add(l3, 3); +z02 = Sh.Ids.const(Ck.Ids(), 0); +i2 : Sx.Ins = Sx.Ins.pure{l2, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [l1], [0]}; +i3 = Tt.Test.ins(l2, Ck.Ids(), lc); +end = Tail.end(Ck.Label()); +v1 = Tr.Tree.set(Sx.Val, St.Vals(), l1, St.Number(n, more)); +v2 = Tr.Tree.set(Sx.Val, v1, l2, Sp.Lit(n)); +v3 = Tr.Tree.set(Sx.Val, v2, lc, Sx.Val.bool{As.Other(n)}); +s0 = F.Lane.at(f, St.Vals(), St.Clear(n, more), Ck.Label(), Tail.code(Ck.Ids(), Ck.Label()), end, 3n+Nat.add(12n, r)); +s1 = F.Lane.at(f, v1, St.Clear(n, more), Ck.Label(), [i2, i3], end, 2n+Nat.add(12n, r)); +s2 = F.Lane.at(f, v2, St.Clear(n, more), Ck.Label(), [i3], end, 1n+Nat.add(12n, r)); +s3 = F.Lane.at(f, v3, St.Clear(n, more), Ck.Label(), Nil{}, end, Nat.add(12n, r)); +en0 = next.of(F.Fix.c(f), s0, s1, Sp.load.var(l1, Tt.Ty.three(), 12, 12, Tt.Ty.three(), St.Number(n, more), F.Lane.at(f, St.Vals(), St.Clear(n, more), Ck.Label(), [i2, i3], end, 2n+Nat.add(12n, r)), F.Fix.c(f), As.Bare(), K.p2.fst(F.Has(f, St.Vals(), 12, Sp.Var(12, Tt.Ty.three())), F.Yes(U32.is_lt(12, F.Fix.n0(f))), St.input(n, n, more, As.Bare())), St.number(n, more))); +en1 = next.of(F.Fix.c(f), s1, s2, Sp.pure(l2, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [l1], [0], F.Lane.at(f, v1, St.Clear(n, more), Ck.Label(), [i3], end, 1n+Nat.add(12n, r)), F.Fix.c(f), As.Bare(), [St.Number(n, more)], Sp.Lit(n), Sp.values.one(F.Lane.at(f, v1, St.Clear(n, more), Ck.Label(), [i3], end, 1n+Nat.add(12n, r)), F.Fix.c(f), l1, St.Number(n, more), F.has.new(f, St.Vals(), l1, St.Number(n, more))), {==})); +hz2 = F.keep(f, v1, l2, Sp.Lit(n), z02, Sp.Lit(0), F.keep(f, St.Vals(), l1, St.Number(n, more), z02, Sp.Lit(0), St.zero(n, n, more, As.Bare()), neq.one(Unit{})), neq.two(Unit{})); +en2 = next.of(F.Fix.c(f), s2, s3, Sp.pure(lc, Tt.Ty.bool(), Sx.Opc.INotEqual{}, [l2, z02], Nil{}, F.Lane.at(f, v2, St.Clear(n, more), Ck.Label(), Nil{}, end, Nat.add(12n, r)), F.Fix.c(f), As.Bare(), [Sp.Lit(n), Sp.Lit(0)], Sx.Val.bool{As.Other(n)}, Sp.values.two(F.Lane.at(f, v2, St.Clear(n, more), Ck.Label(), Nil{}, end, Nat.add(12n, r)), F.Fix.c(f), l2, z02, Sp.Lit(n), Sp.Lit(0), F.has.new(f, v1, l2, Sp.Lit(n)), hz2), {==})); (+bs => step.same(F.Fix.c(f), s0, s1, bs, en0, Sp.load.var(l1, Tt.Ty.three(), 12, 12, Tt.Ty.three(), St.Number(n, more), F.Lane.at(f, St.Vals(), St.Clear(n, more), Ck.Label(), [i2, i3], end, 2n+Nat.add(12n, r)), F.Fix.c(f), bs, K.p2.fst(F.Has(f, St.Vals(), 12, Sp.Var(12, Tt.Ty.three())), F.Yes(U32.is_lt(12, F.Fix.n0(f))), St.input(n, n, more, As.Bare())), St.number(n, more))), same.eq(2n, F.Fix.c(f), As.Next(F.Fix.c(f), s0), s1, en0, (+bs => step.same(F.Fix.c(f), s1, s2, bs, en1, Sp.pure(l2, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [l1], [0], F.Lane.at(f, v1, St.Clear(n, more), Ck.Label(), [i3], end, 1n+Nat.add(12n, r)), F.Fix.c(f), bs, [St.Number(n, more)], Sp.Lit(n), Sp.values.one(F.Lane.at(f, v1, St.Clear(n, more), Ck.Label(), [i3], end, 1n+Nat.add(12n, r)), F.Fix.c(f), l1, St.Number(n, more), F.has.new(f, St.Vals(), l1, St.Number(n, more))), {==})), same.eq(1n, F.Fix.c(f), As.Next(F.Fix.c(f), s1), s2, en1, (+bs => step.same(F.Fix.c(f), s2, s3, bs, en2, Sp.pure(lc, Tt.Ty.bool(), Sx.Opc.INotEqual{}, [l2, z02], Nil{}, F.Lane.at(f, v2, St.Clear(n, more), Ck.Label(), Nil{}, end, Nat.add(12n, r)), F.Fix.c(f), bs, [Sp.Lit(n), Sp.Lit(0)], Sx.Val.bool{As.Other(n)}, Sp.values.two(F.Lane.at(f, v2, St.Clear(n, more), Ck.Label(), Nil{}, end, Nat.add(12n, r)), F.Fix.c(f), l2, z02, Sp.Lit(n), Sp.Lit(0), F.has.new(f, v1, l2, Sp.Lit(n)), hz2), {==})), Unit{}))))))))))))))

# LAW: a lane whose number is not 0 ends within 71 steps
def quiet(+n: U32, +more: List<&2, Sx.Val>, +r: Nat, +h: As.Yes(As.Other(n))) -> Od.Quiet(71n, Ck.Code(), As.Begin(n, more, Nat.add(71n, r))):
  As.skip.to(59n, 12n, 71n, Ck.Code(), As.Begin(n, more, Nat.add(71n, r)),
    F.Lane.at(Ck.Fix(n, n, more, As.Bare()), Tail.vals(St.Vals(), Ck.Label(), n, more), St.Clear(n, more), Ck.Label(), Nil{}, Tail.end(Ck.Label()), Nat.add(12n, r)),
    {==}, Equal.trans(Ln.Lane, As.Steps(59n, Ck.Code(), As.Begin(n, more, Nat.add(71n, r))), As.Steps(59n, Ck.Code(), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0())), F.Lane.at(Ck.Fix(n, n, more, As.Bare()), Tail.vals(St.Vals(), Ck.Label(), n, more), St.Clear(n, more), Ck.Label(), Nil{}, Tail.end(Ck.Label()), Nat.add(12n, r)), Equal.cong(Ln.Lane, Ln.Lane, l => As.Steps(59n, Ck.Code(), l), As.Begin(n, more, Nat.add(71n, r)), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0()), begin.eq(n, more, r)), (+f = Ck.Fix(n, n, more, As.Bare()); +c = F.Fix.c(f); +z0 = Sh.Ids.const(Ck.Ids(), 0); +tc = Tail.code(Ck.Ids(), Ck.Label()); +te = Tail.end(Ck.Label()); +clr = Tt.Vars.clear(28n, St.Var0(), z0, tc); +p2 : Nat = 3n+Nat.add(12n, r); +p1 = Nat.add(28n, p2); +l0 : Ln.Lane = Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{St.Input(n, more), Ck.First()}, Nil{}, Ck.Label(), Tt.Vars.make(28n, St.Var0(), clr), te, None{}, Nat.add(28n, p1)}; +l28a : Ln.Lane = Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, S.Made.vals(28n, St.Var0(), Ck.First(), Tr.Tree.none{}), Ln.Vars{S.Made.vt(28n, Ck.First(), St.Input(n, more)), S.Made.nx(28n, Ck.First())}, Nil{}, Ck.Label(), clr, te, None{}, p1}; +l28 = F.Lane.at(f, St.Vals(), St.Made(n, more), Ck.Label(), clr, te, p1); +l56a = F.Lane.at(f, St.Vals(), S.Cleared(S.Made.ss(28n, Ck.First()), St.Made(n, more)), Ck.Label(), tc, te, p2); +l56 = F.Lane.at(f, St.Vals(), St.Clear(n, more), Ck.Label(), tc, te, p2); +l59 = F.Lane.at(f, Tail.vals(St.Vals(), Ck.Label(), n, more), St.Clear(n, more), Ck.Label(), Nil{}, te, Nat.add(12n, r)); +h28 = Equal.trans(Ln.Lane, As.Steps(28n, c, l0), l28a, l28, steps.make(28n, Mm.Self{n, 0n, Mm.Clock.new()}, c, St.Var0(), Ck.First(), Tr.Tree.none{}, St.Input(n, more), Ck.Label(), clr, te, p1), made.eq(n, more, Ck.Label(), clr, te, p1)); +h56 = Equal.trans(Ln.Lane, As.Steps(28n, c, l28), l56a, l56, steps.clear.n(S.Made.ss(28n, Ck.First()), 28n, count.ss(Unit{}), f, St.Var0(), z0, St.Vals(), St.Made(n, more), Ck.Label(), tc, te, p2, St.zero(n, n, more, As.Bare()), St.ready(n, n, more, As.Bare())), Equal.cong(F.Vals(), Ln.Lane, vt => F.Lane.at(f, St.Vals(), vt, Ck.Label(), tc, te, p2), S.Cleared(S.Made.ss(28n, Ck.First()), St.Made(n, more)), St.Clear(n, more), clear.open(n, more))); +h59 = {(+l1 = U32.inc(Ck.Label()); +l2 = U32.inc(l1); +l3 = U32.inc(l2); +lc = U32.add(l3, 3); +z02 = Sh.Ids.const(Ck.Ids(), 0); +i2 : Sx.Ins = Sx.Ins.pure{l2, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [l1], [0]}; +i3 = Tt.Test.ins(l2, Ck.Ids(), lc); +end = Tail.end(Ck.Label()); +v1 = Tr.Tree.set(Sx.Val, St.Vals(), l1, St.Number(n, more)); +v2 = Tr.Tree.set(Sx.Val, v1, l2, Sp.Lit(n)); +v3 = Tr.Tree.set(Sx.Val, v2, lc, Sx.Val.bool{As.Other(n)}); +s0 = F.Lane.at(f, St.Vals(), St.Clear(n, more), Ck.Label(), Tail.code(Ck.Ids(), Ck.Label()), end, 3n+Nat.add(12n, r)); +s1 = F.Lane.at(f, v1, St.Clear(n, more), Ck.Label(), [i2, i3], end, 2n+Nat.add(12n, r)); +s2 = F.Lane.at(f, v2, St.Clear(n, more), Ck.Label(), [i3], end, 1n+Nat.add(12n, r)); +s3 = F.Lane.at(f, v3, St.Clear(n, more), Ck.Label(), Nil{}, end, Nat.add(12n, r)); +en0 = next.of(F.Fix.c(f), s0, s1, Sp.load.var(l1, Tt.Ty.three(), 12, 12, Tt.Ty.three(), St.Number(n, more), F.Lane.at(f, St.Vals(), St.Clear(n, more), Ck.Label(), [i2, i3], end, 2n+Nat.add(12n, r)), F.Fix.c(f), As.Bare(), K.p2.fst(F.Has(f, St.Vals(), 12, Sp.Var(12, Tt.Ty.three())), F.Yes(U32.is_lt(12, F.Fix.n0(f))), St.input(n, n, more, As.Bare())), St.number(n, more))); +en1 = next.of(F.Fix.c(f), s1, s2, Sp.pure(l2, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [l1], [0], F.Lane.at(f, v1, St.Clear(n, more), Ck.Label(), [i3], end, 1n+Nat.add(12n, r)), F.Fix.c(f), As.Bare(), [St.Number(n, more)], Sp.Lit(n), Sp.values.one(F.Lane.at(f, v1, St.Clear(n, more), Ck.Label(), [i3], end, 1n+Nat.add(12n, r)), F.Fix.c(f), l1, St.Number(n, more), F.has.new(f, St.Vals(), l1, St.Number(n, more))), {==})); +hz2 = F.keep(f, v1, l2, Sp.Lit(n), z02, Sp.Lit(0), F.keep(f, St.Vals(), l1, St.Number(n, more), z02, Sp.Lit(0), St.zero(n, n, more, As.Bare()), neq.one(Unit{})), neq.two(Unit{})); +en2 = next.of(F.Fix.c(f), s2, s3, Sp.pure(lc, Tt.Ty.bool(), Sx.Opc.INotEqual{}, [l2, z02], Nil{}, F.Lane.at(f, v2, St.Clear(n, more), Ck.Label(), Nil{}, end, Nat.add(12n, r)), F.Fix.c(f), As.Bare(), [Sp.Lit(n), Sp.Lit(0)], Sx.Val.bool{As.Other(n)}, Sp.values.two(F.Lane.at(f, v2, St.Clear(n, more), Ck.Label(), Nil{}, end, Nat.add(12n, r)), F.Fix.c(f), l2, z02, Sp.Lit(n), Sp.Lit(0), F.has.new(f, v1, l2, Sp.Lit(n)), hz2), {==})); Equal.trans(Ln.Lane, As.Steps(2n, F.Fix.c(f), As.Next(F.Fix.c(f), s0)), As.Steps(2n, F.Fix.c(f), s1), s3, Equal.cong(Ln.Lane, Ln.Lane, x3 => As.Steps(2n, F.Fix.c(f), x3), As.Next(F.Fix.c(f), s0), s1, en0), Equal.trans(Ln.Lane, As.Steps(1n, F.Fix.c(f), As.Next(F.Fix.c(f), s1)), As.Steps(1n, F.Fix.c(f), s2), s3, Equal.cong(Ln.Lane, Ln.Lane, x3 => As.Steps(1n, F.Fix.c(f), x3), As.Next(F.Fix.c(f), s1), s2, en1), en2))) : {As.Steps(3n, F.Fix.c(f), F.Lane.at(f, St.Vals(), St.Clear(n, more), Ck.Label(), Tail.code(Ck.Ids(), Ck.Label()), Tail.end(Ck.Label()), 3n+Nat.add(12n, r))) == F.Lane.at(f, Tail.vals(St.Vals(), Ck.Label(), n, more), St.Clear(n, more), Ck.Label(), Nil{}, Tail.end(Ck.Label()), Nat.add(12n, r)) : Ln.Lane}}; Equal.trans(Ln.Lane, As.Steps(59n, Ck.Code(), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0())), As.Steps(59n, Ck.Code(), l0), l59, Equal.cong(Ln.Lane, Ln.Lane, x => As.Steps(59n, Ck.Code(), x), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0()), l0, begin.at.open(n, more, r, Ck.Ids(), Ck.Label(), St.Var0())), (%St.fix.c(n, n, more, As.Bare()) : {As.Steps(59n, _, l0) == l59 : Ln.Lane}; Equal.trans(Ln.Lane, As.Steps(59n, c, l0), As.Steps(31n, c, As.Steps(28n, c, l0)), l59, steps.add(28n, 31n, c, l0), Equal.trans(Ln.Lane, As.Steps(31n, c, As.Steps(28n, c, l0)), As.Steps(31n, c, l28), l59, Equal.cong(Ln.Lane, Ln.Lane, x2 => As.Steps(31n, c, x2), As.Steps(28n, c, l0), l28, h28), Equal.trans(Ln.Lane, As.Steps(31n, c, l28), As.Steps(3n, c, As.Steps(28n, c, l28)), l59, steps.add(28n, 3n, c, l28), Equal.trans(Ln.Lane, As.Steps(3n, c, As.Steps(28n, c, l28)), As.Steps(3n, c, l56), l59, Equal.cong(Ln.Lane, Ln.Lane, x2 => As.Steps(3n, c, x2), As.Steps(28n, c, l28), l56, h56), h59)))))))), first(n, more, r), rest(n, more, r, h))
