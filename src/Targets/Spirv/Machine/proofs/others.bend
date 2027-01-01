import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/value.bend as Vl
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/proofs/order.bend as Od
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
import ../../../../Shared/proofs/nums.bend as Nu

# The lanes of the machine but the lane 0 only end
# ================================================

def quiet.eq(+k: Nat, +c: Ln.Code, +l1: Ln.Lane, +l2: Ln.Lane, e: {l1 == l2 : Ln.Lane}, q: Od.Quiet(k, c, l2)) ->
  Od.Quiet(k, c, l1):
  %Equal.sym(Ln.Lane, l1, l2, e) : Od.Quiet(k, c, _)
  q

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

def quiet.make(k: Nat, +j: Nat, +me: Mm.Self, +c: Ln.Code, +id: U32, +nx: U32, +vals: F.Vals(), +vt: F.Vals(), +b: U32, +rest: List<&2, Sx.Ins>, +end: Sx.Term, +p: Nat,
  q: Od.Quiet(j, c, Ln.Lane{me, S.Made.vals(k, id, nx, vals), Ln.Vars{S.Made.vt(k, nx, vt), S.Made.nx(k, nx)}, Nil{}, b, rest, end, None{}, p})) ->
  Od.Quiet(Nat.add(k, j), c, Ln.Lane{me, vals, Ln.Vars{vt, nx}, Nil{}, b, Tt.Vars.make(k, id, rest), end, None{}, Nat.add(k, p)}):
  match k q:
    case 0n q:
      q
    case 1n+m q:
      +bs => ({==}, quiet.make(m, j, me, c, U32.inc(id), U32.inc(nx), Tr.Tree.set(Sx.Val, vals, id, Sp.Var(nx, Tt.Ty.word())), Tr.Tree.set(Sx.Val, vt, nx, Ln.Ty.blank(Tt.Ty.to_var())), b, rest, end, p, q))

def quiet.clear(ss: List<&2, U32>, +j: Nat, +f: F.Fix, +id: U32, +zero: U32, +vals: F.Vals(), +vt: F.Vals(), +b: U32, +rest: List<&2, Sx.Ins>, +end: Sx.Term, +p: Nat,
  +z: F.Has(f, vals, zero, Sp.Lit(0)), h: S.Ready(ss, id, f, vals, vt),
  q: Od.Quiet(j, F.Fix.c(f), F.Lane.at(f, vals, S.Cleared(ss, vt), b, rest, end, p))) ->
  Od.Quiet(Nat.add(S.Count(ss), j), F.Fix.c(f), F.Lane.at(f, vals, vt, b, Tt.Vars.clear(S.Count(ss), id, zero, rest), end, Nat.add(S.Count(ss), p))):
  match ss h q:
    case Nil{} _ q:
      q
    case Con{+s, +more} Tuple{+a, (+o, h2)} q:
      +vt2 = Tr.Tree.set(Sx.Val, vt, s, Sp.Lit(0))
      +code = Tt.Vars.clear(S.Count(more), U32.inc(id), zero, rest)
      +left = Nat.add(S.Count(more), p)
      As.quiet.step(Nat.add(S.Count(more), j), F.Fix.c(f),
        F.Lane.at(f, vals, vt, b, Con{Sx.Ins.store{id, zero, False{}}, code}, end, 1n+left),
        F.Lane.at(f, vals, vt2, b, code, end, left),
        +bs => Sp.store.var(id, zero, s, Tt.Ty.word(), Ln.Ty.blank(Tt.Ty.to_var()), Sp.Lit(0), F.Lane.at(f, vals, vt, b, code, end, left), F.Fix.c(f), bs, a, z, o),
        quiet.clear(more, j, f, U32.inc(id), zero, vals, vt2, b, rest, end, p, z, h2, q))

def quiet.clear.n(+ss: List<&2, U32>, +k: Nat, +j: Nat, e: {S.Count(ss) == k : Nat}, +f: F.Fix, +id: U32, +zero: U32, +vals: F.Vals(), +vt: F.Vals(), +b: U32, +rest: List<&2, Sx.Ins>, +end: Sx.Term, +p: Nat,
  +z: F.Has(f, vals, zero, Sp.Lit(0)), h: S.Ready(ss, id, f, vals, vt),
  q: Od.Quiet(j, F.Fix.c(f), F.Lane.at(f, vals, S.Cleared(ss, vt), b, rest, end, p))) ->
  Od.Quiet(Nat.add(k, j), F.Fix.c(f), F.Lane.at(f, vals, vt, b, Tt.Vars.clear(k, id, zero, rest), end, Nat.add(k, p))):
  %e : Od.Quiet(Nat.add(_, j), F.Fix.c(f), F.Lane.at(f, vals, vt, b, Tt.Vars.clear(_, id, zero, rest), end, Nat.add(_, p)))
  quiet.clear(ss, j, f, id, zero, vals, vt, b, rest, end, p, z, h, q)

# Machine facts and startup bridges
# ---------------------------------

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

def Z.tail(+ids: Sh.Ids, +nc: U32) -> Tt.Tail:
  +n1 = U32.inc(nc)
  +lz = U32.inc(n1)
  Tt.Tail{[Sx.Ins.load{nc, Tt.Ty.three(), 12, False{}},
    Sx.Ins.pure{n1, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [nc], [0]},
    Tt.Test.ins(n1, ids, U32.add(lz, 3))],
    Sx.Merge.selection{lz},
    Sx.Term.cond{U32.add(lz, 3), U32.add(lz, 1), U32.add(lz, 2)}}

def If.no(c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.if{_, _, b, _}:
      b
    case _:
      Sh.Code.end{}

def a.is() -> {Ck.A(Ma.Machine.shader()) == Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, If.no(Ck.A(Ma.Machine.shader())), Sh.Code.end{}} : Sh.Code}: {==}
def t.is() -> {Ck.T(Ma.Machine.shader()) == Sh.Exp.var{0} : Sh.Exp}: {==}
def z.is() -> {Ck.Z(Ma.Machine.shader()) == Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, If.no(Ck.Z(Ma.Machine.shader())), Sh.Code.end{}} : Sh.Code}: {==}
def h0.num() -> {Tt.Code.next(Ck.A(Ma.Machine.shader()), 121) == 155 : U32}: {==}
def nc.num() -> {Tt.Code.next(Ck.B(Ma.Machine.shader()), 161) == 2706 : U32}: {==}
def var0.is() -> {St.Var0() == 92 : U32}: {==}
def vals.num() -> {S.Made.vals(Nu.n28(), 92, Ck.First(), Tr.Tree.none{}) == St.Vals() : F.Vals()}: {==}
def count.ss() -> {S.Count(S.Made.ss(Nu.n28(), Ck.First())) == Nu.n28() : Nat}: {==}
def ss.open() -> {S.Made.ss(Nu.n28(), Ck.First()) == Con{Ck.First(), S.Made.ss(Nu.n27(), U32.inc(Ck.First()))} : List<&2, U32>}: {==}
def zeros.open() -> {S.Zeros(Nu.n28()) == Con{0, S.Zeros(Nu.n27())} : List<&2, U32>}: {==}

def u32.map(-f: U32 -> U32, +x: U32, +x0: U32, +y0: U32, ex: {x == x0 : U32}, ey: {f(x0) == y0 : U32}) -> {f(x) == y0 : U32}:
  %Equal.sym(U32, x, x0, ex) : {f(_) == y0 : U32}
  ey

def neq.u32(+a: U32, +a0: U32, +b: U32, +b0: U32, ea: {a == a0 : U32}, eb: {b == b0 : U32}, e: {U32.is_eq(a0, b0) == False{} : Bool}) ->
  {U32.is_eq(a, b) == False{} : Bool}:
  %Equal.sym(U32, a, a0, ea) : {U32.is_eq(_, b) == False{} : Bool}
  %Equal.sym(U32, b, b0, eb) : {U32.is_eq(a0, _) == False{} : Bool}
  e

def var0.eq() -> {Sh.Ids.var(Ck.Ids(), 0) == St.Var0() : U32}:
  %Equal.sym(Sh.Ids, Ck.Ids(), Ks.Ids0(), Ck.ids.is()) : {Sh.Ids.var(_, 0) == St.Var0() : U32}
  Equal.sym(U32, St.Var0(), 92, var0.is())

def const.zero.is() -> {Sh.Ids.const(Ck.Ids(), 0) == 18 : U32}:
  %Equal.sym(Sh.Ids, Ck.Ids(), Ks.Ids0(), Ck.ids.is()) : {Sh.Ids.const(_, 0) == 18 : U32}
  {==}

def vals.open() -> {S.Made.vals(Nu.n28(), St.Var0(), Ck.First(), Tr.Tree.none{}) == St.Vals() : F.Vals()}:
  %Equal.sym(U32, St.Var0(), 92, var0.is()) : {S.Made.vals(Nu.n28(), _, Ck.First(), Tr.Tree.none{}) == St.Vals() : F.Vals()}
  vals.num()

def first.tail(+ids: Sh.Ids, +l: U32) ->
  {S.Shader.first(Ck.A(Ma.Machine.shader()), ids, l) == Tt.Tail{Tail.code(ids, l), Sx.Merge.selection{U32.inc(U32.inc(U32.inc(l)))}, Tail.end(l)} : Tt.Tail}:
  {==}

# u: with a variable in its context a checker compares the two by name, and does not make the shader
def head.open(-u: Unit) -> {As.Head() == Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label())) : Tt.Tail}:
  {==}

def head.start(+ids: Sh.Ids, +l: U32) ->
  {Tt.Tail.start(Ma.Vars.count(), ids, Tt.Tail{Tail.code(ids, l), Sx.Merge.selection{U32.inc(U32.inc(U32.inc(l)))}, Tail.end(l)}) ==
    Tt.Tail{Tt.Vars.make(Nu.n28(), Sh.Ids.var(ids, 0), Tt.Vars.clear(Nu.n28(), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), Tail.code(ids, l))), Sx.Merge.selection{U32.inc(U32.inc(U32.inc(l)))}, Tail.end(l)} : Tt.Tail}:
  {==}

def head.is() ->
  {As.Head() == Tt.Tail{Tt.Vars.make(Nu.n28(), Sh.Ids.var(Ck.Ids(), 0), Tt.Vars.clear(Nu.n28(), Sh.Ids.var(Ck.Ids(), 0), Sh.Ids.const(Ck.Ids(), 0), Tail.code(Ck.Ids(), Ck.Label()))), Sx.Merge.selection{U32.inc(U32.inc(U32.inc(Ck.Label())))}, Tail.end(Ck.Label())} : Tt.Tail}:
  +t0 : Tt.Tail = Tt.Tail{Tail.code(Ck.Ids(), Ck.Label()), Sx.Merge.selection{U32.inc(U32.inc(U32.inc(Ck.Label())))}, Tail.end(Ck.Label())}
  +ht : Tt.Tail = Tt.Tail{Tt.Vars.make(Nu.n28(), Sh.Ids.var(Ck.Ids(), 0), Tt.Vars.clear(Nu.n28(), Sh.Ids.var(Ck.Ids(), 0), Sh.Ids.const(Ck.Ids(), 0), Tail.code(Ck.Ids(), Ck.Label()))), Sx.Merge.selection{U32.inc(U32.inc(U32.inc(Ck.Label())))}, Tail.end(Ck.Label())}
  Equal.trans(Tt.Tail, As.Head(), Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label())), ht, head.open(Unit{}),
    Equal.trans(Tt.Tail, Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label())), Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), t0), ht,
      Equal.cong(Tt.Tail, Tt.Tail, t => Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), t), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label()), t0, first.tail(Ck.Ids(), Ck.Label())),
      head.start(Ck.Ids(), Ck.Label())))

def Begin.at(+n: U32, +more: List<&2, Sx.Val>, +r: Nat, +ids: Sh.Ids, +l: U32, +v0: U32) -> Ln.Lane:
  Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{St.Input(n, more), Ck.First()}, Nil{}, l,
    Tt.Vars.make(Nu.n28(), v0, Tt.Vars.clear(Nu.n28(), v0, Sh.Ids.const(ids, 0), Tail.code(ids, l))),
    Tail.end(l), None{}, Nat.add(Nu.n28(), Nat.add(Nu.n28(), 3n+Nat.add(12n, r)))}

def Begin.of(+n: U32, +more: List<&2, Sx.Val>, +r: Nat, +l: U32, +t: Tt.Tail) -> Ln.Lane:
  Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{St.Input(n, more), Ck.First()}, Nil{}, l, Tt.Tail.code(t), Tt.Tail.end(t), None{}, Nat.add(Nu.n71(), r)}

def begin.open(+n: U32, +more: List<&2, Sx.Val>, +r: Nat) -> {As.Begin(n, more, Nat.add(Nu.n71(), r)) == Begin.of(n, more, r, Ck.Label(), As.Head()) : Ln.Lane}:
  {==}

def begin.tail(+n: U32, +more: List<&2, Sx.Val>, +r: Nat, +ids: Sh.Ids, +l: U32, +v0: U32) ->
  {Begin.of(n, more, r, l, Tt.Tail{Tt.Vars.make(Nu.n28(), v0, Tt.Vars.clear(Nu.n28(), v0, Sh.Ids.const(ids, 0), Tail.code(ids, l))), Sx.Merge.selection{U32.inc(U32.inc(U32.inc(l)))}, Tail.end(l)}) ==
    Begin.at(n, more, r, ids, l, v0) : Ln.Lane}:
  {==}

def begin.eq(+n: U32, +more: List<&2, Sx.Val>, +r: Nat) -> {As.Begin(n, more, Nat.add(Nu.n71(), r)) == Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0()) : Ln.Lane}:
  +ht : Tt.Tail = Tt.Tail{Tt.Vars.make(Nu.n28(), Sh.Ids.var(Ck.Ids(), 0), Tt.Vars.clear(Nu.n28(), Sh.Ids.var(Ck.Ids(), 0), Sh.Ids.const(Ck.Ids(), 0), Tail.code(Ck.Ids(), Ck.Label()))), Sx.Merge.selection{U32.inc(U32.inc(U32.inc(Ck.Label())))}, Tail.end(Ck.Label())}
  Equal.trans(Ln.Lane, As.Begin(n, more, Nat.add(Nu.n71(), r)), Begin.of(n, more, r, Ck.Label(), As.Head()), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0()),
    begin.open(n, more, r),
    Equal.trans(Ln.Lane, Begin.of(n, more, r, Ck.Label(), As.Head()), Begin.of(n, more, r, Ck.Label(), ht), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0()),
      Equal.cong(Tt.Tail, Ln.Lane, t => Begin.of(n, more, r, Ck.Label(), t), As.Head(), ht, head.is()),
      Equal.trans(Ln.Lane, Begin.of(n, more, r, Ck.Label(), ht), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), Sh.Ids.var(Ck.Ids(), 0)), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0()),
        begin.tail(n, more, r, Ck.Ids(), Ck.Label(), Sh.Ids.var(Ck.Ids(), 0)),
        Equal.cong(U32, Ln.Lane, v => Begin.at(n, more, r, Ck.Ids(), Ck.Label(), v), Sh.Ids.var(Ck.Ids(), 0), St.Var0(), var0.eq()))))

def made.eq(+n: U32, +more: List<&2, Sx.Val>, +b: U32, +code: List<&2, Sx.Ins>, +end: Sx.Term, +left: Nat) ->
  {Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, S.Made.vals(Nu.n28(), St.Var0(), Ck.First(), Tr.Tree.none{}), Ln.Vars{S.Made.vt(Nu.n28(), Ck.First(), St.Input(n, more)), S.Made.nx(Nu.n28(), Ck.First())}, Nil{}, b, code, end, None{}, left} ==
    F.Lane.at(Ck.Fix(n, n, more, As.Bare()), St.Vals(), St.Made(n, more), b, code, end, left) : Ln.Lane}:
  +fo : F.Fix = F.Fix{Ck.Code(), n, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(Nu.n28(), Ck.First()), S.Made.nx(Nu.n28(), Ck.First()), n, more, As.Bare()}
  %Equal.sym(F.Fix, Ck.Fix(n, n, more, As.Bare()), fo, St.fix.open(n, n, more, As.Bare())) :
    {Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, S.Made.vals(Nu.n28(), St.Var0(), Ck.First(), Tr.Tree.none{}), Ln.Vars{S.Made.vt(Nu.n28(), Ck.First(), St.Input(n, more)), S.Made.nx(Nu.n28(), Ck.First())}, Nil{}, b, code, end, None{}, left} ==
      F.Lane.at(_, St.Vals(), St.Made(n, more), b, code, end, left) : Ln.Lane}
  %Equal.sym(F.Vals(), S.Made.vals(Nu.n28(), St.Var0(), Ck.First(), Tr.Tree.none{}), St.Vals(), vals.open()) :
    {Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, _, Ln.Vars{S.Made.vt(Nu.n28(), Ck.First(), St.Input(n, more)), S.Made.nx(Nu.n28(), Ck.First())}, Nil{}, b, code, end, None{}, left} ==
      F.Lane.at(fo, St.Vals(), St.Made(n, more), b, code, end, left) : Ln.Lane}
  {==}

def fix.ids.of(+c: Ln.Code, +a: U32, +ids: Sh.Ids, +n0: U32, +ss: List<&2, U32>, +nx: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) ->
  {F.Fix.ids(F.Fix{c, a, 0n, Mm.Clock.new(), ids, n0, ss, nx, lane, more, t}) == ids : Sh.Ids}:
  {==}

def fix.ids(+n: U32, +more: List<&2, Sx.Val>) -> {F.Fix.ids(Ck.Fix(n, n, more, As.Bare())) == Ck.Ids() : Sh.Ids}:
  +f = Ck.Fix(n, n, more, As.Bare())
  +fo : F.Fix = F.Fix{Ck.Code(), n, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(Nu.n28(), Ck.First()), S.Made.nx(Nu.n28(), Ck.First()), n, more, As.Bare()}
  Equal.trans(Sh.Ids, F.Fix.ids(f), F.Fix.ids(fo), Ck.Ids(),
    Equal.cong(F.Fix, Sh.Ids, x => F.Fix.ids(x), f, fo, St.fix.open(n, n, more, As.Bare())),
    fix.ids.of(Ck.Code(), n, Ck.Ids(), Ck.Label(), S.Made.ss(Nu.n28(), Ck.First()), S.Made.nx(Nu.n28(), Ck.First()), n, more, As.Bare()))

def next.if(+ae: Sh.Code, +l: U32) ->
  {Tt.Code.next(Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ae, Sh.Code.end{}}, U32.inc(l)) ==
    Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4)) : U32}:
  {==}

def h0.is() -> {Tt.Code.next(If.no(Ck.A(Ma.Machine.shader())), U32.add(U32.inc(U32.inc(U32.inc(Ck.Label()))), 4)) == 155 : U32}:
  +ae = If.no(Ck.A(Ma.Machine.shader()))
  +sa : Sh.Code = Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ae, Sh.Code.end{}}
  +h0 = Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(Ck.Label()))), 4))
  Equal.trans(U32, h0, Tt.Code.next(sa, U32.inc(Ck.Label())), 155,
    Equal.sym(U32, Tt.Code.next(sa, U32.inc(Ck.Label())), h0, next.if(ae, Ck.Label())),
    Equal.trans(U32, Tt.Code.next(sa, U32.inc(Ck.Label())), Tt.Code.next(Ck.A(Ma.Machine.shader()), U32.inc(Ck.Label())), 155,
      Equal.cong(Sh.Code, U32, x => Tt.Code.next(x, U32.inc(Ck.Label())), sa, Ck.A(Ma.Machine.shader()), Equal.sym(Sh.Code, Ck.A(Ma.Machine.shader()), sa, a.is())),
      u32.map(x => Tt.Code.next(Ck.A(Ma.Machine.shader()), x), U32.inc(Ck.Label()), 121, 155, u32.map(x => U32.inc(x), Ck.Label(), 120, 121, Ck.label.is(), {==}), h0.num())))

def nc.is() -> {Tt.Code.next(Ck.B(Ma.Machine.shader()), U32.inc(U32.inc(U32.add(Tt.Code.next(If.no(Ck.A(Ma.Machine.shader())), U32.add(U32.inc(U32.inc(U32.inc(Ck.Label()))), 4)), 4)))) == 2706 : U32}:
  +h0 = Tt.Code.next(If.no(Ck.A(Ma.Machine.shader())), U32.add(U32.inc(U32.inc(U32.inc(Ck.Label()))), 4))
  u32.map(x => Tt.Code.next(Ck.B(Ma.Machine.shader()), x), U32.inc(U32.inc(U32.add(h0, 4))), 161, 2706, u32.map(x => U32.inc(U32.inc(U32.add(x, 4))), h0, 155, 161, h0.is(), {==}), nc.num())

def var0.has(+f: F.Fix, +vals: F.Vals(), +s: U32, +rest: List<&2, U32>, h: F.Vars(Con{s, rest}, 0, f, vals)) ->
  F.Has(f, vals, Sh.Ids.var(F.Fix.ids(f), 0), Sp.Var(s, Tt.Ty.word())):
  match h:
    case ((a, _), _): a

def slot0.has(+s: U32, +ss: List<&2, U32>, +v: U32, +vs: List<&2, U32>, +vt: F.Vals(), h: E.Slots(Con{s, ss}, Con{v, vs}, vt)) ->
  {Tr.Tree.get(Sx.Val, vt, s) == Some{Sp.Lit(v)} : Maybe<&2, Sx.Val>}:
  match h:
    case (a, _): a

def placed.rw(+a1: Sh.Code, +a2: Sh.Code, +t1: Sh.Exp, +t2: Sh.Exp, +b: Sh.Code, +c1: Sh.Code, +c2: Sh.Code, +f: F.Fix, +l: U32,
  ea: {a1 == a2 : Sh.Code}, et: {t1 == t2 : Sh.Exp}, ec: {c1 == c2 : Sh.Code},
  p: C.Placed(S.Shader.rest(a1, t1, b, c1, F.Fix.ids(f), l), f)) ->
  C.Placed(S.Shader.rest(a2, t2, b, c2, F.Fix.ids(f), l), f):
  %ea : C.Placed(S.Shader.rest(_, t2, b, c2, F.Fix.ids(f), l), f)
  %et : C.Placed(S.Shader.rest(a1, _, b, c2, F.Fix.ids(f), l), f)
  %ec : C.Placed(S.Shader.rest(a1, t1, b, _, F.Fix.ids(f), l), f)
  p

# Last 15 steps: first lane test, loop test (False), second lane test, leave
# --------------------------------------------------------------------------

def tail.from(+f: F.Fix, +ae: Sh.Code, +sb: Sh.Code, +ze: Sh.Code, +l: U32, +vals: F.Vals(), +vt: F.Vals(), +n: U32, +more: List<&2, Sx.Val>, +r: Nat,
  +ho: As.Yes(As.Other(n)),
  +pl: C.Placed(S.Shader.rest(Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ae, Sh.Code.end{}}, Sh.Exp.var{0}, sb, Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ze, Sh.Code.end{}}, F.Fix.ids(f), l), f),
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
  Od.Quiet(15n, F.Fix.c(f), F.Lane.at(f, vals, vt, l, Tail.code(F.Fix.ids(f), l), Tail.end(l), 3n+Nat.add(12n, r))):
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
  +el1 = u32.map(x => U32.inc(x), l, 120, 121, el, {==})
  +el2 = u32.map(x => U32.inc(U32.inc(x)), l, 120, 122, el, {==})
  +elc = u32.map(x => U32.add(U32.inc(U32.inc(U32.inc(x))), 3), l, 120, 126, el, {==})
  +ehl = u32.map(x => U32.add(x, 4), h0, 155, 159, eh0, {==})
  +ehy = u32.map(x => U32.inc(U32.add(x, 4)), h0, 155, 160, eh0, {==})
  +en1 = u32.map(x => U32.inc(x), nc, 2706, 2707, enc, {==})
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
  +hz2 = F.keep(f, vs1, l2, Sp.Lit(n), z0, Sp.Lit(0), F.keep(f, vals, l1, St.Number(n, more), z0, Sp.Lit(0), hz, neq.u32(z0, 18, l1, 121, ez0, el1, {==})), neq.u32(z0, 18, l2, 122, ez0, el2, {==}))
  +hv0_59 = F.keep(f, vs2, lc, Sx.Val.bool{As.Other(n)}, v0, Sp.Var(Ck.First(), Tt.Ty.word()),
    F.keep(f, vs1, l2, Sp.Lit(n), v0, Sp.Var(Ck.First(), Tt.Ty.word()),
      F.keep(f, vals, l1, St.Number(n, more), v0, Sp.Var(Ck.First(), Tt.Ty.word()), hv0, neq.u32(v0, 92, l1, 121, ev0, el1, {==})),
      neq.u32(v0, 92, l2, 122, ev0, el2, {==})), neq.u32(v0, 92, lc, 126, ev0, elc, {==}))
  +hz59 = F.keep(f, vs2, lc, Sx.Val.bool{As.Other(n)}, z0, Sp.Lit(0), hz2, neq.u32(z0, 18, lc, 126, ez0, elc, {==}))
  +hz63 = F.keep(f, vs59, hl, Sp.Lit(0), z0, Sp.Lit(0), hz59, neq.u32(z0, 18, hl, 159, ez0, ehl, {==}))
  +hz64 = F.keep(f, vs63, hy, Sx.Val.bool{False{}}, z0, Sp.Lit(0), hz63, neq.u32(z0, 18, hy, 160, ez0, ehy, {==}))
  +hz67 = F.keep(f, vs66, n1, Sp.Lit(n), z0, Sp.Lit(0), F.keep(f, vs64, nc, St.Number(n, more), z0, Sp.Lit(0), hz64, neq.u32(z0, 18, nc, 2706, ez0, enc, {==})), neq.u32(z0, 18, n1, 2707, ez0, en1, {==}))
  +hi64 = F.keep(f, vs63, hy, Sx.Val.bool{False{}}, 12, Sp.Var(12, Tt.Ty.three()),
    F.keep(f, vs59, hl, Sp.Lit(0), 12, Sp.Var(12, Tt.Ty.three()),
      F.keep(f, vs2, lc, Sx.Val.bool{As.Other(n)}, 12, Sp.Var(12, Tt.Ty.three()),
        F.keep(f, vs1, l2, Sp.Lit(n), 12, Sp.Var(12, Tt.Ty.three()),
          F.keep(f, vals, l1, St.Number(n, more), 12, Sp.Var(12, Tt.Ty.three()), hi, neq.u32(12, 12, l1, 121, {==}, el1, {==})),
          neq.u32(12, 12, l2, 122, {==}, el2, {==})), neq.u32(12, 12, lc, 126, {==}, elc, {==})),
      neq.u32(12, 12, hl, 159, {==}, ehl, {==})), neq.u32(12, 12, hy, 160, {==}, ehy, {==}))
  +ai2 : Sx.Ins = Sx.Ins.pure{l2, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [l1], [0]}
  +ai3 = Tt.Test.ins(l2, ids, lc)
  +ae0 = Tail.end(l)
  +le64 : Sx.Term = Sx.Term.cond{hy, U32.add(h0, 1), U32.add(h0, 3)}
  +ze68 : Sx.Term = Sx.Term.cond{zc, U32.add(lz, 1), U32.add(lz, 2)}
  +zi2 : Sx.Ins = Sx.Ins.pure{n1, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [nc], [0]}
  +zi3 = Tt.Test.ins(n1, ids, zc)
  quiet.load(14n, f, vals, vt, l, l1, Tt.Ty.three(), 12, 12, Tt.Ty.three(), St.Number(n, more), [ai2, ai3], ae0, 2n+Nat.add(12n, r), hi, hn,
    quiet.pure(13n, f, vs1, vt, l, l2, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [l1], [0], [ai3], ae0, 1n+Nat.add(12n, r), [St.Number(n, more)], Sp.Lit(n),
      Sp.values.one(F.Lane.at(f, vs1, vt, l, [ai3], ae0, 1n+Nat.add(12n, r)), F.Fix.c(f), l1, St.Number(n, more), F.has.new(f, vals, l1, St.Number(n, more))), {==},
      quiet.pure(12n, f, vs2, vt, l, lc, Tt.Ty.bool(), Sx.Opc.INotEqual{}, [l2, z0], Nil{}, Nil{}, ae0, Nat.add(12n, r), [Sp.Lit(n), Sp.Lit(0)], Sx.Val.bool{As.Other(n)},
        Sp.values.two(F.Lane.at(f, vs2, vt, l, Nil{}, ae0, Nat.add(12n, r)), F.Fix.c(f), l2, z0, Sp.Lit(n), Sp.Lit(0), F.has.new(f, vs1, l2, Sp.Lit(n)), hz2), {==},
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
                              quiet.leave(f, vs68, vt, lz, r)))))))))))))))

def quiet.run(+f: F.Fix, +c0: Ln.Code, +ids: Sh.Ids, +l: U32, +v0: U32, +vals: F.Vals(), +vt_made: F.Vals(), +vt_clear: F.Vals(),
  +ss: List<&2, U32>, +zs: List<&2, U32>, +sa: Sh.Code, +st: Sh.Exp, +sb: Sh.Code, +sc: Sh.Code, +ae: Sh.Code, +ze: Sh.Code,
  +n: U32, +more: List<&2, Sx.Val>, +r: Nat, +h: As.Yes(As.Other(n)),
  +ec: {F.Fix.c(f) == c0 : Ln.Code},
  +ef: {F.Fix.ids(f) == ids : Sh.Ids},
  +ev0: {Sh.Ids.var(ids, 0) == v0 : U32},
  +ev92: {v0 == 92 : U32},
  +ez18: {Sh.Ids.const(ids, 0) == 18 : U32},
  +el: {l == 120 : U32},
  +ea: {sa == Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ae, Sh.Code.end{}} : Sh.Code},
  +et: {st == Sh.Exp.var{0} : Sh.Exp},
  +ez: {sc == Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ze, Sh.Code.end{}} : Sh.Code},
  +eh0: {Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4)) == 155 : U32},
  +enc: {Tt.Code.next(sb, U32.inc(U32.inc(U32.add(Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4)), 4)))) == 2706 : U32},
  +ess: {ss == Con{Ck.First(), S.Made.ss(Nu.n27(), U32.inc(Ck.First()))} : List<&2, U32>},
  +ezs: {zs == Con{0, S.Zeros(Nu.n27())} : List<&2, U32>},
  +ecs: {S.Count(ss) == Nu.n28() : Nat},
  +em_eq: {Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, S.Made.vals(Nu.n28(), v0, Ck.First(), Tr.Tree.none{}), Ln.Vars{S.Made.vt(Nu.n28(), Ck.First(), St.Input(n, more)), S.Made.nx(Nu.n28(), Ck.First())}, Nil{}, l, Tt.Vars.clear(Nu.n28(), v0, Sh.Ids.const(ids, 0), Tail.code(ids, l)), Tail.end(l), None{}, Nat.add(Nu.n28(), 3n+Nat.add(12n, r))} == F.Lane.at(f, vals, vt_made, l, Tt.Vars.clear(Nu.n28(), v0, Sh.Ids.const(ids, 0), Tail.code(ids, l)), Tail.end(l), Nat.add(Nu.n28(), 3n+Nat.add(12n, r))) : Ln.Lane},
  +eclr: {S.Cleared(ss, vt_made) == vt_clear : F.Vals()},
  +pl: C.Placed(S.Shader.rest(sa, st, sb, sc, F.Fix.ids(f), l), f),
  +hvs: F.Vars(ss, 0, f, vals),
  +hsl: E.Slots(ss, zs, vt_clear),
  +hz0: F.Has(f, vals, Sh.Ids.const(ids, 0), Sp.Lit(0)),
  +hi: F.Has(f, vals, 12, Sp.Var(12, Tt.Ty.three())),
  +hn: {Tr.Tree.get(Sx.Val, vt_clear, 12) == Some{St.Number(n, more)} : Maybe<&2, Sx.Val>},
  hready: S.Ready(ss, v0, f, vals, vt_made)) ->
  Od.Quiet(Nu.n71(), c0, Begin.at(n, more, r, ids, l, v0)):
  +c = F.Fix.c(f)
  +z0 = Sh.Ids.const(ids, 0)
  +tc = Tail.code(ids, l)
  +te = Tail.end(l)
  +clr = Tt.Vars.clear(Nu.n28(), v0, z0, tc)
  +p2 : Nat = 3n+Nat.add(12n, r)
  +p1 = Nat.add(Nu.n28(), p2)
  +hz : F.Has(f, vals, Sh.Ids.const(F.Fix.ids(f), 0), Sp.Lit(0)) =
    (%Equal.sym(Sh.Ids, F.Fix.ids(f), ids, ef) : F.Has(f, vals, Sh.Ids.const(_, 0), Sp.Lit(0)); hz0)
  +efv0 : {Sh.Ids.var(F.Fix.ids(f), 0) == 92 : U32} =
    (%Equal.sym(Sh.Ids, F.Fix.ids(f), ids, ef) : {Sh.Ids.var(_, 0) == 92 : U32}; Equal.trans(U32, Sh.Ids.var(ids, 0), v0, 92, ev0, ev92))
  +efz0 : {Sh.Ids.const(F.Fix.ids(f), 0) == 18 : U32} =
    (%Equal.sym(Sh.Ids, F.Fix.ids(f), ids, ef) : {Sh.Ids.const(_, 0) == 18 : U32}; ez18)
  q15 : Od.Quiet(15n, c, F.Lane.at(f, vals, vt_clear, l, tc, te, p2)) =
    quiet.eq(15n, c,
      F.Lane.at(f, vals, vt_clear, l, tc, te, p2),
      F.Lane.at(f, vals, vt_clear, l, Tail.code(F.Fix.ids(f), l), te, p2),
      Equal.cong(Sh.Ids, Ln.Lane, x => F.Lane.at(f, vals, vt_clear, l, Tail.code(x, l), te, p2),
        ids, F.Fix.ids(f), Equal.sym(Sh.Ids, F.Fix.ids(f), ids, ef)),
      tail.from(f, ae, sb, ze, l, vals, vt_clear, n, more, r, h,
        placed.rw(sa, Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ae, Sh.Code.end{}}, st, Sh.Exp.var{0}, sb, sc, Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ze, Sh.Code.end{}}, f, l, ea, et, ez, pl),
        var0.has(f, vals, Ck.First(), S.Made.ss(Nu.n27(), U32.inc(Ck.First())), (%ess : F.Vars(_, 0, f, vals); hvs)),
        slot0.has(Ck.First(), S.Made.ss(Nu.n27(), U32.inc(Ck.First())), 0, S.Zeros(Nu.n27()), vt_clear, (%ess : E.Slots(_, Con{0, S.Zeros(Nu.n27())}, vt_clear); %ezs : E.Slots(ss, _, vt_clear); hsl)),
        hz, hi, hn, el, eh0, enc, efv0, efz0))
  quiet.code(Nu.n71(), c, c0, Begin.at(n, more, r, ids, l, v0), ec,
    quiet.make(Nu.n28(), Nu.n43(), Mm.Self{n, 0n, Mm.Clock.new()}, c, v0, Ck.First(), Tr.Tree.none{}, St.Input(n, more), l, clr, te, p1,
      quiet.eq(Nu.n43(), c,
        Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, S.Made.vals(Nu.n28(), v0, Ck.First(), Tr.Tree.none{}), Ln.Vars{S.Made.vt(Nu.n28(), Ck.First(), St.Input(n, more)), S.Made.nx(Nu.n28(), Ck.First())}, Nil{}, l, clr, te, None{}, p1},
        F.Lane.at(f, vals, vt_made, l, clr, te, p1), em_eq,
        quiet.clear.n(ss, Nu.n28(), 15n, ecs, f, v0, z0, vals, vt_made, l, tc, te, p2, hz0, hready,
          quiet.eq(15n, c, F.Lane.at(f, vals, S.Cleared(ss, vt_made), l, tc, te, p2), F.Lane.at(f, vals, vt_clear, l, tc, te, p2),
            Equal.cong(F.Vals(), Ln.Lane, x => F.Lane.at(f, vals, x, l, tc, te, p2), S.Cleared(ss, vt_made), vt_clear, eclr), q15)))))

# LAW: a lane whose number is not 0 ends within 71 steps
def quiet(+n: U32, +more: List<&2, Sx.Val>, +r: Nat, +h: As.Yes(As.Other(n))) -> Od.Quiet(Nu.n71(), Ck.Code(), As.Begin(n, more, Nat.add(Nu.n71(), r))):
  +f = Ck.Fix(n, n, more, As.Bare())
  +tc = Tail.code(Ck.Ids(), Ck.Label())
  +clr = Tt.Vars.clear(Nu.n28(), St.Var0(), Sh.Ids.const(Ck.Ids(), 0), tc)
  +p1 = Nat.add(Nu.n28(), 3n+Nat.add(12n, r))
  quiet.eq(Nu.n71(), Ck.Code(), As.Begin(n, more, Nat.add(Nu.n71(), r)), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0()), begin.eq(n, more, r),
    quiet.run(f, Ck.Code(), Ck.Ids(), Ck.Label(), St.Var0(), St.Vals(), St.Made(n, more), St.Clear(n, more),
      S.Made.ss(Nu.n28(), Ck.First()), S.Zeros(Nu.n28()),
      Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()),
      If.no(Ck.A(Ma.Machine.shader())), If.no(Ck.Z(Ma.Machine.shader())),
      n, more, r, h, St.fix.c(n, n, more, As.Bare()), fix.ids(n, more), var0.eq(), var0.is(), const.zero.is(), Ck.label.is(),
      a.is(), t.is(), z.is(), h0.is(), nc.is(), ss.open(), zeros.open(), count.ss(),
      made.eq(n, more, Ck.Label(), clr, Tail.end(Ck.Label()), p1), {==},
      Tn.placed(n, n, more, As.Bare()), St.vars(n, n, more, As.Bare()), St.slots(n, more),
      St.zero(n, n, more, As.Bare()), K.p2.fst(F.Has(f, St.Vals(), 12, Sp.Var(12, Tt.Ty.three())), F.Yes(U32.is_lt(12, F.Fix.n0(f))), St.input(n, n, more, As.Bare())),
      St.number(n, more), St.ready(n, n, more, As.Bare())))
