import Base
import ../../../../Shared/num/int.bend as I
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
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ./ks.bend as Ks
import ./checks.bend as Ck
import ./start.bend as St
import ./turn.bend as Tn

# The two questions of a lane for its number
# ==========================================

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# Lanes by computation
# --------------------

# the lane after a step
def Step(s: Maybe<&2, Ln.Stepped>, +l: Ln.Lane) -> Ln.Lane:
  match s:
    case Some{Ln.Stepped{Some{m}, _}}:
      m
    case _:
      l

def Bare() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.none{}}

def Next(+c: Ln.Code, +l: Ln.Lane) -> Ln.Lane:
  Step(Ln.Lane.step(l, c, Bare()), l)

def Steps(j: Nat, +c: Ln.Code, +l: Ln.Lane) -> Ln.Lane:
  match j:
    case 0n:
      l
    case 1n+p:
      Steps(p, c, Next(c, l))

# the next j steps do the same with all buffers, which they do not change
def Same(j: Nat, +c: Ln.Code, +l: Ln.Lane) -> Type:
  match j:
    case 0n:
      Unit
    case 1n+p:
      Od.And(@+bs: Mm.Buffers -> {Ln.Lane.step(l, c, bs) == Some{Ln.Stepped{Some{Next(c, l)}, bs}} : Maybe<&2, Ln.Stepped>}, Same(p, c, Next(c, l)))

def quiet.step(+k: Nat, +c: Ln.Code, +l: Ln.Lane, +m: Ln.Lane, h: @+bs: Mm.Buffers -> {Ln.Lane.step(l, c, bs) == Some{Ln.Stepped{Some{m}, bs}} : Maybe<&2, Ln.Stepped>}, q: Od.Quiet(k, c, m)) ->
  Od.Quiet(1n+k, c, l):
  +bs => (%Equal.sym(Maybe<&2, Ln.Stepped>, Ln.Lane.step(l, c, bs), Some{Ln.Stepped{Some{m}, bs}}, h(bs)) : Od.Quiet.after(_, bs, x => Od.Quiet(k, c, x)); ({==}, q))

def skip(j: Nat, +k: Nat, +c: Ln.Code, +l: Ln.Lane, h: Same(j, c, l), q: Od.Quiet(k, c, Steps(j, c, l))) -> Od.Quiet(Nat.add(j, k), c, l):
  match j h:
    case 0n _:
      q
    case 1n++p Tuple{a, b}:
      quiet.step(Nat.add(p, k), c, l, Next(c, l), a, skip(p, k, c, Next(c, l), b, q))

# the same with all that is computed as an equation
def skip.to(+j: Nat, +k: Nat, +t: Nat, +c: Ln.Code, +l: Ln.Lane, +m: Ln.Lane, d: {Nat.add(j, k) == t : Nat}, e: {Steps(j, c, l) == m : Ln.Lane}, h: Same(j, c, l), q: Od.Quiet(k, c, m)) ->
  Od.Quiet(t, c, l):
  %d : Od.Quiet(_, c, l)
  skip(j, k, c, l, h, (%Equal.sym(Ln.Lane, Steps(j, c, l), m, e) : Od.Quiet(k, c, _); q))

# the lane that goes to a branch, with b as what it asks
def Asks(e: Sx.Term) -> U32:
  match e:
    case Sx.Term.cond{x, _, _}:
      x
    case _:
      0

def End(l: Ln.Lane) -> Sx.Term:
  match l:
    case Ln.Lane{_, _, _, _, _, _, e, _, _}:
      e

def With(+l: Ln.Lane, b: Bool) -> Ln.Lane:
  match b:
    case False{}:
      Ln.Lane.with(l, Asks(End(l)), Sx.Val.bool{False{}})
    case True{}:
      Ln.Lane.with(l, Asks(End(l)), Sx.Val.bool{True{}})

# The lane of the number n
# ------------------------

def Head() -> Tt.Tail:
  Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label()))

# before its first step
def Begin(+n: U32, more: List<&2, Sx.Val>, turns: Nat) -> Ln.Lane:
  Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{St.Input(n, more), Ck.First()}, Nil{}, Ck.Label(), Tt.Tail.code(Head()), Tt.Tail.end(Head()), None{}, turns}

# whether the number is not 0
def Other(n: U32) -> Bool:
  I.Int.is_ne(32n, Me.Word.of(n), Word.zero(32n))

# at the first question for the number of the lane, and at the second one
def One(+n: U32, +more: List<&2, Sx.Val>, +r: Nat, b: Bool) -> Ln.Lane:
  With(Steps(59n, Ck.Code(), Begin(n, more, Nat.add(71n, r))), b)

def Two(+n: U32, +more: List<&2, Sx.Val>, +r: Nat, b: Bool) -> Ln.Lane:
  With(Steps(9n, Ck.Code(), One(n, more, r, True{})), b)

# Step and quiet helpers for last
# -------------------------------

def steps.add(a: Nat, +b: Nat, +c: Ln.Code, +l: Ln.Lane) -> {Steps(Nat.add(a, b), c, l) == Steps(b, c, Steps(a, c, l)) : Ln.Lane}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      steps.add(p, b, c, Next(c, l))

def steps.one(+k: Nat, +c: Ln.Code, +l0: Ln.Lane, +l1: Ln.Lane, +l2: Ln.Lane,
  h1: {Next(c, l0) == l1 : Ln.Lane}, h2: {Steps(k, c, l1) == l2 : Ln.Lane}) ->
  {Steps(1n+k, c, l0) == l2 : Ln.Lane}:
  Equal.trans(Ln.Lane, Steps(k, c, Next(c, l0)), Steps(k, c, l1), l2,
    Equal.cong(Ln.Lane, Ln.Lane, x => Steps(k, c, x), Next(c, l0), l1, h1), h2)

def steps.code(+j: Nat, +c1: Ln.Code, +c2: Ln.Code, +l: Ln.Lane, +m: Ln.Lane, ec: {c1 == c2 : Ln.Code}, h: {Steps(j, c1, l) == m : Ln.Lane}) ->
  {Steps(j, c2, l) == m : Ln.Lane}:
  %ec : {Steps(j, _, l) == m : Ln.Lane}
  h

def steps.three(+c: Ln.Code, +l0: Ln.Lane, +l1: Ln.Lane, +l2: Ln.Lane, +l3: Ln.Lane,
  h1: {Steps(28n, c, l0) == l1 : Ln.Lane},
  h2: {Steps(28n, c, l1) == l2 : Ln.Lane},
  h3: {Steps(3n, c, l2) == l3 : Ln.Lane}) ->
  {Steps(59n, c, l0) == l3 : Ln.Lane}:
  Equal.trans(Ln.Lane, Steps(59n, c, l0), Steps(31n, c, Steps(28n, c, l0)), l3,
    steps.add(28n, 31n, c, l0),
    Equal.trans(Ln.Lane, Steps(31n, c, Steps(28n, c, l0)), Steps(31n, c, l1), l3,
      Equal.cong(Ln.Lane, Ln.Lane, x => Steps(31n, c, x), Steps(28n, c, l0), l1, h1),
      Equal.trans(Ln.Lane, Steps(31n, c, l1), Steps(3n, c, Steps(28n, c, l1)), l3,
        steps.add(28n, 3n, c, l1),
        Equal.trans(Ln.Lane, Steps(3n, c, Steps(28n, c, l1)), Steps(3n, c, l2), l3,
          Equal.cong(Ln.Lane, Ln.Lane, x => Steps(3n, c, x), Steps(28n, c, l1), l2, h2),
          h3))))

def steps.nine(+c: Ln.Code, +l0: Ln.Lane, +l1: Ln.Lane, +l2: Ln.Lane, +l3: Ln.Lane,
  h1: {Steps(3n, c, l0) == l1 : Ln.Lane},
  h2: {Steps(3n, c, l1) == l2 : Ln.Lane},
  h3: {Steps(3n, c, l2) == l3 : Ln.Lane}) ->
  {Steps(9n, c, l0) == l3 : Ln.Lane}:
  Equal.trans(Ln.Lane, Steps(9n, c, l0), Steps(6n, c, Steps(3n, c, l0)), l3,
    steps.add(3n, 6n, c, l0),
    Equal.trans(Ln.Lane, Steps(6n, c, Steps(3n, c, l0)), Steps(6n, c, l1), l3,
      Equal.cong(Ln.Lane, Ln.Lane, x => Steps(6n, c, x), Steps(3n, c, l0), l1, h1),
      Equal.trans(Ln.Lane, Steps(6n, c, l1), Steps(3n, c, Steps(3n, c, l1)), l3,
        steps.add(3n, 3n, c, l1),
        Equal.trans(Ln.Lane, Steps(3n, c, Steps(3n, c, l1)), Steps(3n, c, l2), l3,
          Equal.cong(Ln.Lane, Ln.Lane, x => Steps(3n, c, x), Steps(3n, c, l1), l2, h2),
          h3))))

def next.of(+c: Ln.Code, +l: Ln.Lane, +m: Ln.Lane,
  e: {Ln.Lane.step(l, c, Bare()) == Some{Ln.Stepped{Some{m}, Bare()}} : Maybe<&2, Ln.Stepped>}) -> {Next(c, l) == m : Ln.Lane}:
  Equal.cong(Maybe<&2, Ln.Stepped>, Ln.Lane, s => Step(s, l), Ln.Lane.step(l, c, Bare()), Some{Ln.Stepped{Some{m}, Bare()}}, e)

def next.load(+f: F.Fix, +vals: F.Vals(), +vt: F.Vals(), +b0: U32, +r: U32, +ty: Sx.Ty, +p: U32, +s: U32, +u: Sx.Ty, +v: Sx.Val, +rest: List<&2, Sx.Ins>, +end: Sx.Term, +left: Nat,
  +hp: F.Has(f, vals, p, Sp.Var(s, u)), +hv: {Tr.Tree.get(Sx.Val, vt, s) == Some{v} : Maybe<&2, Sx.Val>}) ->
  {Next(F.Fix.c(f), F.Lane.at(f, vals, vt, b0, Con{Sx.Ins.load{r, ty, p, False{}}, rest}, end, 1n+left)) == F.Lane.at(f, Tr.Tree.set(Sx.Val, vals, r, v), vt, b0, rest, end, left) : Ln.Lane}:
  next.of(F.Fix.c(f), F.Lane.at(f, vals, vt, b0, Con{Sx.Ins.load{r, ty, p, False{}}, rest}, end, 1n+left), F.Lane.at(f, Tr.Tree.set(Sx.Val, vals, r, v), vt, b0, rest, end, left),
    Sp.load.var(r, ty, p, s, u, v, F.Lane.at(f, vals, vt, b0, rest, end, left), F.Fix.c(f), Bare(), hp, hv))

def next.pure(+f: F.Fix, +vals: F.Vals(), +vt: F.Vals(), +b0: U32, +r: U32, +ty: Sx.Ty, +o: Sx.Opc, +xs: List<&2, U32>, +ns: List<&2, U32>, +rest: List<&2, Sx.Ins>, +end: Sx.Term, +left: Nat,
  +vs: List<&2, Sx.Val>, +v: Sx.Val,
  +hxs: {Ln.Lane.values(xs, F.Lane.at(f, vals, vt, b0, rest, end, left), F.Fix.c(f)) == Some{vs} : Maybe<&2, List<&2, Sx.Val>>},
  +ho: {Vl.Val.apply(o, vs, ns, ty, Ln.Code.exact(F.Fix.c(f))) == Some{v} : Maybe<&2, Sx.Val>}) ->
  {Next(F.Fix.c(f), F.Lane.at(f, vals, vt, b0, Con{Sx.Ins.pure{r, ty, o, xs, ns}, rest}, end, 1n+left)) == F.Lane.at(f, Tr.Tree.set(Sx.Val, vals, r, v), vt, b0, rest, end, left) : Ln.Lane}:
  next.of(F.Fix.c(f), F.Lane.at(f, vals, vt, b0, Con{Sx.Ins.pure{r, ty, o, xs, ns}, rest}, end, 1n+left), F.Lane.at(f, Tr.Tree.set(Sx.Val, vals, r, v), vt, b0, rest, end, left),
    Sp.pure(r, ty, o, xs, ns, F.Lane.at(f, vals, vt, b0, rest, end, left), F.Fix.c(f), Bare(), vs, v, hxs, ho))

def next.goto(+f: F.Fix, +vals: F.Vals(), +vt: F.Vals(), +b0: U32, +to: U32, t: Tt.Tail, +p: Nat, +hb: J.Block.at(f, to, t)) ->
  {Next(F.Fix.c(f), F.Lane.at(f, vals, vt, b0, Nil{}, Sx.Term.branch{to}, 1n+p)) == F.Lane.at(f, vals, vt, to, Tt.Tail.code(t), Tt.Tail.end(t), p) : Ln.Lane}:
  match t hb:
    case Tt.Tail{+code, +g, +end} hb:
      next.of(F.Fix.c(f), F.Lane.at(f, vals, vt, b0, Nil{}, Sx.Term.branch{to}, 1n+p), F.Lane.at(f, vals, vt, to, code, end, p),
        (%Equal.sym(Maybe<&2, Sx.Block>, Ln.Code.block(F.Fix.c(f), to), Some{Sx.Block{to, Nil{}, code, g, end}}, hb) :
          {Ln.Stepped.on(Maybe.bind(&2, Sx.Block, Ln.Lane, _, +bl => Maybe.map(&2, Tr.Tree<Sx.Val>, Ln.Lane,
            ws => Ln.Lane.enter(F.Lane.at(f, vals, vt, b0, Nil{}, Sx.Term.branch{to}, p), ws, bl),
            Ln.Phis.go(Ln.Block.phis(bl), vals, F.Lane.at(f, vals, vt, b0, Nil{}, Sx.Term.branch{to}, p), F.Fix.c(f), b0))), Bare())
            == Some{Ln.Stepped{Some{F.Lane.at(f, vals, vt, to, code, end, p)}, Bare()}} : Maybe<&2, Ln.Stepped>}; {==}))

def next.cond(+f: F.Fix, +vals: F.Vals(), +vt: F.Vals(), +b0: U32, +x: U32, +yes: U32, +no: U32, +b: Bool, t: Tt.Tail, +p: Nat,
  +hx: F.Has(f, vals, x, Sx.Val.bool{b}), +hb: J.Block.at(f, Bool.pick(U32, b, yes, no), t)) ->
  {Next(F.Fix.c(f), F.Lane.at(f, vals, vt, b0, Nil{}, Sx.Term.cond{x, yes, no}, 1n+p)) == F.Lane.at(f, vals, vt, Bool.pick(U32, b, yes, no), Tt.Tail.code(t), Tt.Tail.end(t), p) : Ln.Lane}:
  match t hb:
    case Tt.Tail{+code, +g, +end} hb:
      next.of(F.Fix.c(f), F.Lane.at(f, vals, vt, b0, Nil{}, Sx.Term.cond{x, yes, no}, 1n+p), F.Lane.at(f, vals, vt, Bool.pick(U32, b, yes, no), code, end, p),
        (%Equal.sym(Maybe<&2, Sx.Val>, F.Val(f, vals, x), Some{Sx.Val.bool{b}}, hx) :
          {Maybe.bind(&2, Bool, Ln.Stepped, Maybe.bind(&2, Sx.Val, Bool, _, v => Ln.Val.bool(v)),
            y => Ln.Stepped.on(Ln.Lane.goto(F.Lane.at(f, vals, vt, b0, Nil{}, Sx.Term.cond{x, yes, no}, p), F.Fix.c(f), Bool.pick(U32, y, yes, no)), Bare()))
            == Some{Ln.Stepped{Some{F.Lane.at(f, vals, vt, Bool.pick(U32, b, yes, no), code, end, p)}, Bare()}} : Maybe<&2, Ln.Stepped>};
         %Equal.sym(Maybe<&2, Sx.Block>, Ln.Code.block(F.Fix.c(f), Bool.pick(U32, b, yes, no)), Some{Sx.Block{Bool.pick(U32, b, yes, no), Nil{}, code, g, end}}, hb) :
           {Ln.Stepped.on(Maybe.bind(&2, Sx.Block, Ln.Lane, _, +bl => Maybe.map(&2, Tr.Tree<Sx.Val>, Ln.Lane,
             ws => Ln.Lane.enter(F.Lane.at(f, vals, vt, b0, Nil{}, Sx.Term.cond{x, yes, no}, p), ws, bl),
             Ln.Phis.go(Ln.Block.phis(bl), vals, F.Lane.at(f, vals, vt, b0, Nil{}, Sx.Term.cond{x, yes, no}, p), F.Fix.c(f), b0))), Bare())
             == Some{Ln.Stepped{Some{F.Lane.at(f, vals, vt, Bool.pick(U32, b, yes, no), code, end, p)}, Bare()}} : Maybe<&2, Ln.Stepped>};
         {==}))

def with.cond(+f: F.Fix, +vals: F.Vals(), +vt: F.Vals(), +b0: U32, +code: List<&2, Sx.Ins>, +x: U32, +yes: U32, +no: U32, +left: Nat, b: Bool) ->
  {With(F.Lane.at(f, vals, vt, b0, code, Sx.Term.cond{x, yes, no}, left), b) ==
    F.Lane.at(f, Tr.Tree.set(Sx.Val, vals, x, Sx.Val.bool{b}), vt, b0, code, Sx.Term.cond{x, yes, no}, left) : Ln.Lane}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def quiet.code(+k: Nat, +c1: Ln.Code, +c2: Ln.Code, +l: Ln.Lane, ec: {c1 == c2 : Ln.Code}, q: Od.Quiet(k, c1, l)) -> Od.Quiet(k, c2, l):
  %ec : Od.Quiet(k, _, l)
  q

def quiet.lane(+k: Nat, +c: Ln.Code, +l1: Ln.Lane, +l2: Ln.Lane, e: {l1 == l2 : Ln.Lane}, q: Od.Quiet(k, c, l2)) -> Od.Quiet(k, c, l1):
  %Equal.sym(Ln.Lane, l1, l2, e) : Od.Quiet(k, c, _)
  q

def quiet.leave(+f: F.Fix, +vals: F.Vals(), +vt: F.Vals(), +b0: U32, +p: Nat) ->
  Od.Quiet(1n, F.Fix.c(f), F.Lane.at(f, vals, vt, b0, Nil{}, Sx.Term.leave{}, 1n+p)):
  +bs => {==}

def quiet.goto(+k: Nat, +f: F.Fix, +vals: F.Vals(), +vt: F.Vals(), +b0: U32, +to: U32, t: Tt.Tail, +p: Nat,
  +hb: J.Block.at(f, to, t), q: Od.Quiet(k, F.Fix.c(f), F.Lane.at(f, vals, vt, to, Tt.Tail.code(t), Tt.Tail.end(t), p))) ->
  Od.Quiet(1n+k, F.Fix.c(f), F.Lane.at(f, vals, vt, b0, Nil{}, Sx.Term.branch{to}, 1n+p)):
  match t hb q:
    case Tt.Tail{+code, +g, +end} hb q:
      +bs => (%Equal.sym(Maybe<&2, Sx.Block>, Ln.Code.block(F.Fix.c(f), to), Some{Sx.Block{to, Nil{}, code, g, end}}, hb) :
        Od.Quiet.after(Ln.Stepped.on(Maybe.bind(&2, Sx.Block, Ln.Lane, _, +bl => Maybe.map(&2, Tr.Tree<Sx.Val>, Ln.Lane,
          ws => Ln.Lane.enter(F.Lane.at(f, vals, vt, b0, Nil{}, Sx.Term.branch{to}, p), ws, bl),
          Ln.Phis.go(Ln.Block.phis(bl), vals, F.Lane.at(f, vals, vt, b0, Nil{}, Sx.Term.branch{to}, p), F.Fix.c(f), b0))), bs), bs, m => Od.Quiet(k, F.Fix.c(f), m)); ({==}, q))

def quiet.cond(+k: Nat, +f: F.Fix, +vals: F.Vals(), +vt: F.Vals(), +b0: U32, +x: U32, +yes: U32, +no: U32, +b: Bool, t: Tt.Tail, +p: Nat,
  +hx: F.Has(f, vals, x, Sx.Val.bool{b}), +hb: J.Block.at(f, Bool.pick(U32, b, yes, no), t),
  q: Od.Quiet(k, F.Fix.c(f), F.Lane.at(f, vals, vt, Bool.pick(U32, b, yes, no), Tt.Tail.code(t), Tt.Tail.end(t), p))) ->
  Od.Quiet(1n+k, F.Fix.c(f), F.Lane.at(f, vals, vt, b0, Nil{}, Sx.Term.cond{x, yes, no}, 1n+p)):
  match t hb q:
    case Tt.Tail{+code, +g, +end} hb q:
      +bs => (%Equal.sym(Maybe<&2, Sx.Val>, F.Val(f, vals, x), Some{Sx.Val.bool{b}}, hx) :
        Od.Quiet.after(Maybe.bind(&2, Bool, Ln.Stepped, Maybe.bind(&2, Sx.Val, Bool, _, v => Ln.Val.bool(v)),
          y => Ln.Stepped.on(Ln.Lane.goto(F.Lane.at(f, vals, vt, b0, Nil{}, Sx.Term.cond{x, yes, no}, p), F.Fix.c(f), Bool.pick(U32, y, yes, no)), bs)), bs, m => Od.Quiet(k, F.Fix.c(f), m));
        %Equal.sym(Maybe<&2, Sx.Block>, Ln.Code.block(F.Fix.c(f), Bool.pick(U32, b, yes, no)), Some{Sx.Block{Bool.pick(U32, b, yes, no), Nil{}, code, g, end}}, hb) :
          Od.Quiet.after(Ln.Stepped.on(Maybe.bind(&2, Sx.Block, Ln.Lane, _, +bl => Maybe.map(&2, Tr.Tree<Sx.Val>, Ln.Lane,
            ws => Ln.Lane.enter(F.Lane.at(f, vals, vt, b0, Nil{}, Sx.Term.cond{x, yes, no}, p), ws, bl),
            Ln.Phis.go(Ln.Block.phis(bl), vals, F.Lane.at(f, vals, vt, b0, Nil{}, Sx.Term.cond{x, yes, no}, p), F.Fix.c(f), b0))), bs), bs, m => Od.Quiet(k, F.Fix.c(f), m));
        ({==}, q))

# Stage 1: the first 59 steps to One
# ----------------------------------

def steps.make(k: Nat, +me: Mm.Self, +c: Ln.Code, +id: U32, +nx: U32, +vals: F.Vals(), +vt: F.Vals(), +b: U32, +rest: List<&2, Sx.Ins>, +end: Sx.Term, +p: Nat) ->
  {Steps(k, c, Ln.Lane{me, vals, Ln.Vars{vt, nx}, Nil{}, b, Tt.Vars.make(k, id, rest), end, None{}, Nat.add(k, p)}) ==
    Ln.Lane{me, S.Made.vals(k, id, nx, vals), Ln.Vars{S.Made.vt(k, nx, vt), S.Made.nx(k, nx)}, Nil{}, b, rest, end, None{}, p} : Ln.Lane}:
  match k:
    case 0n:
      {==}
    case 1n+q:
      steps.make(q, me, c, U32.inc(id), U32.inc(nx), Tr.Tree.set(Sx.Val, vals, id, Sp.Var(nx, Tt.Ty.word())), Tr.Tree.set(Sx.Val, vt, nx, Ln.Ty.blank(Tt.Ty.to_var())), b, rest, end, p)

def steps.clear.step(+s: U32, +more: List<&2, U32>, +f: F.Fix, +id: U32, +zero: U32, +vals: F.Vals(), +vt: F.Vals(), +b: U32, +rest: List<&2, Sx.Ins>, +end: Sx.Term, +p: Nat,
  +z: F.Has(f, vals, zero, Sp.Lit(0)), +a: F.Has(f, vals, id, Sp.Var(s, Tt.Ty.word())), +o: {Tr.Tree.get(Sx.Val, vt, s) == Some{Ln.Ty.blank(Tt.Ty.to_var())} : Maybe<&2, Sx.Val>},
  ih: {Steps(S.Count(more), F.Fix.c(f), F.Lane.at(f, vals, Tr.Tree.set(Sx.Val, vt, s, Sp.Lit(0)), b, Tt.Vars.clear(S.Count(more), U32.inc(id), zero, rest), end, Nat.add(S.Count(more), p))) ==
    F.Lane.at(f, vals, S.Cleared(more, Tr.Tree.set(Sx.Val, vt, s, Sp.Lit(0))), b, rest, end, p) : Ln.Lane}) ->
  {Steps(1n+S.Count(more), F.Fix.c(f), F.Lane.at(f, vals, vt, b, Con{Sx.Ins.store{id, zero, False{}}, Tt.Vars.clear(S.Count(more), U32.inc(id), zero, rest)}, end, 1n+Nat.add(S.Count(more), p))) ==
    F.Lane.at(f, vals, S.Cleared(more, Tr.Tree.set(Sx.Val, vt, s, Sp.Lit(0))), b, rest, end, p) : Ln.Lane}:
  steps.one(S.Count(more), F.Fix.c(f),
    F.Lane.at(f, vals, vt, b, Con{Sx.Ins.store{id, zero, False{}}, Tt.Vars.clear(S.Count(more), U32.inc(id), zero, rest)}, end, 1n+Nat.add(S.Count(more), p)),
    F.Lane.at(f, vals, Tr.Tree.set(Sx.Val, vt, s, Sp.Lit(0)), b, Tt.Vars.clear(S.Count(more), U32.inc(id), zero, rest), end, Nat.add(S.Count(more), p)),
    F.Lane.at(f, vals, S.Cleared(more, Tr.Tree.set(Sx.Val, vt, s, Sp.Lit(0))), b, rest, end, p),
    next.of(F.Fix.c(f),
      F.Lane.at(f, vals, vt, b, Con{Sx.Ins.store{id, zero, False{}}, Tt.Vars.clear(S.Count(more), U32.inc(id), zero, rest)}, end, 1n+Nat.add(S.Count(more), p)),
      F.Lane.at(f, vals, Tr.Tree.set(Sx.Val, vt, s, Sp.Lit(0)), b, Tt.Vars.clear(S.Count(more), U32.inc(id), zero, rest), end, Nat.add(S.Count(more), p)),
      Sp.store.var(id, zero, s, Tt.Ty.word(), Ln.Ty.blank(Tt.Ty.to_var()), Sp.Lit(0),
        F.Lane.at(f, vals, vt, b, Tt.Vars.clear(S.Count(more), U32.inc(id), zero, rest), end, Nat.add(S.Count(more), p)), F.Fix.c(f), Bare(), a, z, o)),
    ih)

def steps.clear(ss: List<&2, U32>, +f: F.Fix, +id: U32, +zero: U32, +vals: F.Vals(), +vt: F.Vals(), +b: U32, +rest: List<&2, Sx.Ins>, +end: Sx.Term, +p: Nat,
  +z: F.Has(f, vals, zero, Sp.Lit(0)), h: S.Ready(ss, id, f, vals, vt)) ->
  {Steps(S.Count(ss), F.Fix.c(f), F.Lane.at(f, vals, vt, b, Tt.Vars.clear(S.Count(ss), id, zero, rest), end, Nat.add(S.Count(ss), p))) ==
    F.Lane.at(f, vals, S.Cleared(ss, vt), b, rest, end, p) : Ln.Lane}:
  match ss h:
    case Nil{} _:
      {==}
    case Con{+s, +more} Tuple{+a, (+o, h2)}:
      steps.clear.step(s, more, f, id, zero, vals, vt, b, rest, end, p, z, a, o,
        steps.clear(more, f, U32.inc(id), zero, vals, Tr.Tree.set(Sx.Val, vt, s, Sp.Lit(0)), b, rest, end, p, z, h2))

def steps.clear.n(+ss: List<&2, U32>, +j: Nat, e: {S.Count(ss) == j : Nat}, +f: F.Fix, +id: U32, +zero: U32, +vals: F.Vals(), +vt: F.Vals(), +b: U32, +rest: List<&2, Sx.Ins>, +end: Sx.Term, +p: Nat,
  +z: F.Has(f, vals, zero, Sp.Lit(0)), h: S.Ready(ss, id, f, vals, vt)) ->
  {Steps(j, F.Fix.c(f), F.Lane.at(f, vals, vt, b, Tt.Vars.clear(j, id, zero, rest), end, Nat.add(j, p))) ==
    F.Lane.at(f, vals, S.Cleared(ss, vt), b, rest, end, p) : Ln.Lane}:
  %e : {Steps(_, F.Fix.c(f), F.Lane.at(f, vals, vt, b, Tt.Vars.clear(_, id, zero, rest), end, Nat.add(_, p))) == F.Lane.at(f, vals, S.Cleared(ss, vt), b, rest, end, p) : Ln.Lane}
  steps.clear(ss, f, id, zero, vals, vt, b, rest, end, p, z, h)

def Test.code(+ids: Sh.Ids, +id0: U32) -> List<&2, Sx.Ins>:
  [Sx.Ins.load{id0, Tt.Ty.three(), 12, False{}},
   Sx.Ins.pure{U32.inc(id0), Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [id0], [0]},
   Tt.Test.ins(U32.inc(id0), ids, U32.add(U32.inc(U32.inc(id0)), 3))]

def Test.end(+id0: U32) -> Sx.Term:
  Sx.Term.cond{U32.add(U32.inc(U32.inc(id0)), 3), U32.add(U32.inc(U32.inc(id0)), 1), U32.add(U32.inc(U32.inc(id0)), 2)}

def Test.vals(+vals: F.Vals(), +id0: U32, +n: U32, +more: List<&2, Sx.Val>) -> F.Vals():
  Tr.Tree.set(Sx.Val, Tr.Tree.set(Sx.Val, Tr.Tree.set(Sx.Val, vals, id0, St.Number(n, more)), U32.inc(id0), Sp.Lit(n)), U32.add(U32.inc(U32.inc(id0)), 3), Sx.Val.bool{Other(n)})

def Test.tail(+ids: Sh.Ids, +id0: U32) -> Tt.Tail:
  Tt.Tail{Test.code(ids, id0), Sx.Merge.selection{U32.inc(U32.inc(id0))}, Test.end(id0)}

def steps.test.go(+f: F.Fix, +vals: F.Vals(), +vt: F.Vals(), +blk: U32, +id0: U32, +id1: U32, +idc: U32, +ids: Sh.Ids, +end: Sx.Term, +n: U32, +more: List<&2, Sx.Val>, +p: Nat,
  +hi: F.Has(f, vals, 12, Sp.Var(12, Tt.Ty.three())),
  +hn: {Tr.Tree.get(Sx.Val, vt, 12) == Some{St.Number(n, more)} : Maybe<&2, Sx.Val>},
  +hz: F.Has(f, vals, Sh.Ids.const(ids, 0), Sp.Lit(0)),
  +e1: {U32.is_eq(Sh.Ids.const(ids, 0), id0) == False{} : Bool},
  +e2: {U32.is_eq(Sh.Ids.const(ids, 0), id1) == False{} : Bool}) ->
  {Steps(3n, F.Fix.c(f), F.Lane.at(f, vals, vt, blk,
    [Sx.Ins.load{id0, Tt.Ty.three(), 12, False{}},
     Sx.Ins.pure{id1, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [id0], [0]},
     Tt.Test.ins(id1, ids, idc)], end, 3n+p)) ==
    F.Lane.at(f, Tr.Tree.set(Sx.Val, Tr.Tree.set(Sx.Val, Tr.Tree.set(Sx.Val, vals, id0, St.Number(n, more)), id1, Sp.Lit(n)), idc, Sx.Val.bool{Other(n)}), vt, blk, Nil{}, end, p) : Ln.Lane}:
  steps.one(2n, F.Fix.c(f),
    F.Lane.at(f, vals, vt, blk, [Sx.Ins.load{id0, Tt.Ty.three(), 12, False{}}, Sx.Ins.pure{id1, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [id0], [0]}, Tt.Test.ins(id1, ids, idc)], end, 3n+p),
    F.Lane.at(f, Tr.Tree.set(Sx.Val, vals, id0, St.Number(n, more)), vt, blk, [Sx.Ins.pure{id1, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [id0], [0]}, Tt.Test.ins(id1, ids, idc)], end, 2n+p),
    F.Lane.at(f, Tr.Tree.set(Sx.Val, Tr.Tree.set(Sx.Val, Tr.Tree.set(Sx.Val, vals, id0, St.Number(n, more)), id1, Sp.Lit(n)), idc, Sx.Val.bool{Other(n)}), vt, blk, Nil{}, end, p),
    next.load(f, vals, vt, blk, id0, Tt.Ty.three(), 12, 12, Tt.Ty.three(), St.Number(n, more), [Sx.Ins.pure{id1, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [id0], [0]}, Tt.Test.ins(id1, ids, idc)], end, 2n+p, hi, hn),
    steps.one(1n, F.Fix.c(f),
      F.Lane.at(f, Tr.Tree.set(Sx.Val, vals, id0, St.Number(n, more)), vt, blk, [Sx.Ins.pure{id1, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [id0], [0]}, Tt.Test.ins(id1, ids, idc)], end, 2n+p),
      F.Lane.at(f, Tr.Tree.set(Sx.Val, Tr.Tree.set(Sx.Val, vals, id0, St.Number(n, more)), id1, Sp.Lit(n)), vt, blk, [Tt.Test.ins(id1, ids, idc)], end, 1n+p),
      F.Lane.at(f, Tr.Tree.set(Sx.Val, Tr.Tree.set(Sx.Val, Tr.Tree.set(Sx.Val, vals, id0, St.Number(n, more)), id1, Sp.Lit(n)), idc, Sx.Val.bool{Other(n)}), vt, blk, Nil{}, end, p),
      next.pure(f, Tr.Tree.set(Sx.Val, vals, id0, St.Number(n, more)), vt, blk, id1, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [id0], [0], [Tt.Test.ins(id1, ids, idc)], end, 1n+p,
        [St.Number(n, more)], Sp.Lit(n),
        Sp.values.one(F.Lane.at(f, Tr.Tree.set(Sx.Val, vals, id0, St.Number(n, more)), vt, blk, [Tt.Test.ins(id1, ids, idc)], end, 1n+p), F.Fix.c(f), id0, St.Number(n, more), F.has.new(f, vals, id0, St.Number(n, more))), {==}),
      next.pure(f, Tr.Tree.set(Sx.Val, Tr.Tree.set(Sx.Val, vals, id0, St.Number(n, more)), id1, Sp.Lit(n)), vt, blk, idc, Tt.Ty.bool(), Sx.Opc.INotEqual{}, [id1, Sh.Ids.const(ids, 0)], Nil{}, Nil{}, end, p,
        [Sp.Lit(n), Sp.Lit(0)], Sx.Val.bool{Other(n)},
        Sp.values.two(F.Lane.at(f, Tr.Tree.set(Sx.Val, Tr.Tree.set(Sx.Val, vals, id0, St.Number(n, more)), id1, Sp.Lit(n)), vt, blk, Nil{}, end, p), F.Fix.c(f), id1, Sh.Ids.const(ids, 0), Sp.Lit(n), Sp.Lit(0),
          F.has.new(f, Tr.Tree.set(Sx.Val, vals, id0, St.Number(n, more)), id1, Sp.Lit(n)),
          F.keep(f, Tr.Tree.set(Sx.Val, vals, id0, St.Number(n, more)), id1, Sp.Lit(n), Sh.Ids.const(ids, 0), Sp.Lit(0),
            F.keep(f, vals, id0, St.Number(n, more), Sh.Ids.const(ids, 0), Sp.Lit(0), hz, e1), e2)), {==})))

def steps.test(+f: F.Fix, +vals: F.Vals(), +vt: F.Vals(), +blk: U32, +id0: U32, +ids: Sh.Ids, +n: U32, +more: List<&2, Sx.Val>, +p: Nat,
  +hi: F.Has(f, vals, 12, Sp.Var(12, Tt.Ty.three())),
  +hn: {Tr.Tree.get(Sx.Val, vt, 12) == Some{St.Number(n, more)} : Maybe<&2, Sx.Val>},
  +hz: F.Has(f, vals, Sh.Ids.const(ids, 0), Sp.Lit(0)),
  +e1: {U32.is_eq(Sh.Ids.const(ids, 0), id0) == False{} : Bool},
  +e2: {U32.is_eq(Sh.Ids.const(ids, 0), U32.inc(id0)) == False{} : Bool}) ->
  {Steps(3n, F.Fix.c(f), F.Lane.at(f, vals, vt, blk, Test.code(ids, id0), Test.end(id0), 3n+p)) ==
    F.Lane.at(f, Test.vals(vals, id0, n, more), vt, blk, Nil{}, Test.end(id0), p) : Ln.Lane}:
  steps.test.go(f, vals, vt, blk, id0, U32.inc(id0), U32.add(U32.inc(U32.inc(id0)), 3), ids, Test.end(id0), n, more, p, hi, hn, hz, e1, e2)

def first.tail(+ids: Sh.Ids, +l: U32) ->
  {S.Shader.first(Ck.A(Ma.Machine.shader()), ids, l) == Test.tail(ids, U32.inc(l)) : Tt.Tail}:
  {==}

def head.open(-u: Unit) -> {Head() == Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label())) : Tt.Tail}:
  {==}

def head.start(+ids: Sh.Ids, +l: U32) ->
  {Tt.Tail.start(Ma.Vars.count(), ids, Test.tail(ids, U32.inc(l))) ==
    Tt.Tail{Tt.Vars.make(28n, Sh.Ids.var(ids, 0), Tt.Vars.clear(28n, Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), Test.code(ids, U32.inc(l)))), Sx.Merge.selection{U32.inc(U32.inc(U32.inc(l)))}, Test.end(U32.inc(l))} : Tt.Tail}:
  {==}

def head.is(-u: Unit) ->
  {Head() == Tt.Tail{Tt.Vars.make(28n, Sh.Ids.var(Ck.Ids(), 0), Tt.Vars.clear(28n, Sh.Ids.var(Ck.Ids(), 0), Sh.Ids.const(Ck.Ids(), 0), Test.code(Ck.Ids(), U32.inc(Ck.Label())))), Sx.Merge.selection{U32.inc(U32.inc(U32.inc(Ck.Label())))}, Test.end(U32.inc(Ck.Label()))} : Tt.Tail}:
  Equal.trans(Tt.Tail, Head(), Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label())),
    Tt.Tail{Tt.Vars.make(28n, Sh.Ids.var(Ck.Ids(), 0), Tt.Vars.clear(28n, Sh.Ids.var(Ck.Ids(), 0), Sh.Ids.const(Ck.Ids(), 0), Test.code(Ck.Ids(), U32.inc(Ck.Label())))), Sx.Merge.selection{U32.inc(U32.inc(U32.inc(Ck.Label())))}, Test.end(U32.inc(Ck.Label()))},
    head.open(Unit{}),
    Equal.trans(Tt.Tail, Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label())),
      Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), Test.tail(Ck.Ids(), U32.inc(Ck.Label()))),
      Tt.Tail{Tt.Vars.make(28n, Sh.Ids.var(Ck.Ids(), 0), Tt.Vars.clear(28n, Sh.Ids.var(Ck.Ids(), 0), Sh.Ids.const(Ck.Ids(), 0), Test.code(Ck.Ids(), U32.inc(Ck.Label())))), Sx.Merge.selection{U32.inc(U32.inc(U32.inc(Ck.Label())))}, Test.end(U32.inc(Ck.Label()))},
      Equal.cong(Tt.Tail, Tt.Tail, t => Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), t), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label()),
        Test.tail(Ck.Ids(), U32.inc(Ck.Label())), first.tail(Ck.Ids(), Ck.Label())),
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
    Tt.Vars.make(28n, v0, Tt.Vars.clear(28n, v0, Sh.Ids.const(ids, 0), Test.code(ids, U32.inc(l)))),
    Test.end(U32.inc(l)), None{}, Nat.add(28n, Nat.add(28n, 3n+Nat.add(12n, r)))}

def Begin.of(+n: U32, +more: List<&2, Sx.Val>, +r: Nat, +l: U32, +t: Tt.Tail) -> Ln.Lane:
  Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{St.Input(n, more), Ck.First()}, Nil{}, l, Tt.Tail.code(t), Tt.Tail.end(t), None{}, Nat.add(71n, r)}

def begin.open(+n: U32, +more: List<&2, Sx.Val>, +r: Nat) -> {Begin(n, more, Nat.add(71n, r)) == Begin.of(n, more, r, Ck.Label(), Head()) : Ln.Lane}:
  {==}

def begin.tail(+n: U32, +more: List<&2, Sx.Val>, +r: Nat, +ids: Sh.Ids, +l: U32, +v0: U32) ->
  {Begin.of(n, more, r, l, Tt.Tail{Tt.Vars.make(28n, v0, Tt.Vars.clear(28n, v0, Sh.Ids.const(ids, 0), Test.code(ids, U32.inc(l)))), Sx.Merge.selection{U32.inc(U32.inc(U32.inc(l)))}, Test.end(U32.inc(l))}) ==
    Begin.at(n, more, r, ids, l, v0) : Ln.Lane}:
  {==}

def begin.eq.go(+n: U32, +more: List<&2, Sx.Val>, +r: Nat, +ht: Tt.Tail,
  hh: {Head() == ht : Tt.Tail},
  hb: {Begin.of(n, more, r, Ck.Label(), ht) == Begin.at(n, more, r, Ck.Ids(), Ck.Label(), Sh.Ids.var(Ck.Ids(), 0)) : Ln.Lane}) ->
  {Begin(n, more, Nat.add(71n, r)) == Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0()) : Ln.Lane}:
  Equal.trans(Ln.Lane, Begin(n, more, Nat.add(71n, r)), Begin.of(n, more, r, Ck.Label(), Head()), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0()),
    begin.open(n, more, r),
    Equal.trans(Ln.Lane, Begin.of(n, more, r, Ck.Label(), Head()), Begin.of(n, more, r, Ck.Label(), ht), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0()),
      Equal.cong(Tt.Tail, Ln.Lane, t => Begin.of(n, more, r, Ck.Label(), t), Head(), ht, hh),
      Equal.trans(Ln.Lane, Begin.of(n, more, r, Ck.Label(), ht), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), Sh.Ids.var(Ck.Ids(), 0)), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0()),
        hb,
        Equal.cong(U32, Ln.Lane, v => Begin.at(n, more, r, Ck.Ids(), Ck.Label(), v), Sh.Ids.var(Ck.Ids(), 0), St.Var0(), var0.eq(Unit{})))))

def begin.eq(+n: U32, +more: List<&2, Sx.Val>, +r: Nat) -> {Begin(n, more, Nat.add(71n, r)) == Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0()) : Ln.Lane}:
  begin.eq.go(n, more, r,
    Tt.Tail{Tt.Vars.make(28n, Sh.Ids.var(Ck.Ids(), 0), Tt.Vars.clear(28n, Sh.Ids.var(Ck.Ids(), 0), Sh.Ids.const(Ck.Ids(), 0), Test.code(Ck.Ids(), U32.inc(Ck.Label())))), Sx.Merge.selection{U32.inc(U32.inc(U32.inc(Ck.Label())))}, Test.end(U32.inc(Ck.Label()))},
    head.is(Unit{}), begin.tail(n, more, r, Ck.Ids(), Ck.Label(), Sh.Ids.var(Ck.Ids(), 0)))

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

def fix.me(+n: U32, +more: List<&2, Sx.Val>) -> {F.Fix.me(Ck.Fix(n, n, more, Bare())) == Mm.Self{n, 0n, Mm.Clock.new()} : Mm.Self}:
  Equal.trans(Mm.Self, F.Fix.me(Ck.Fix(n, n, more, Bare())),
    F.Fix.me(F.Fix{Ck.Code(), n, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), n, more, Bare()}),
    Mm.Self{n, 0n, Mm.Clock.new()},
    Equal.cong(F.Fix, Mm.Self, x => F.Fix.me(x), Ck.Fix(n, n, more, Bare()),
      F.Fix{Ck.Code(), n, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), n, more, Bare()},
      St.fix.open(n, n, more, Bare())),
    fix.me.of(Ck.Code(), n, Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), n, more, Bare()))

def fix.nx(+n: U32, +more: List<&2, Sx.Val>) -> {F.Fix.nx(Ck.Fix(n, n, more, Bare())) == S.Made.nx(28n, Ck.First()) : U32}:
  Equal.trans(U32, F.Fix.nx(Ck.Fix(n, n, more, Bare())),
    F.Fix.nx(F.Fix{Ck.Code(), n, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), n, more, Bare()}),
    S.Made.nx(28n, Ck.First()),
    Equal.cong(F.Fix, U32, x => F.Fix.nx(x), Ck.Fix(n, n, more, Bare()),
      F.Fix{Ck.Code(), n, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), n, more, Bare()},
      St.fix.open(n, n, more, Bare())),
    fix.nx.of(Ck.Code(), n, Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), n, more, Bare()))

def fix.ids(+n: U32, +more: List<&2, Sx.Val>) -> {F.Fix.ids(Ck.Fix(n, n, more, Bare())) == Ck.Ids() : Sh.Ids}:
  Equal.trans(Sh.Ids, F.Fix.ids(Ck.Fix(n, n, more, Bare())),
    F.Fix.ids(F.Fix{Ck.Code(), n, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), n, more, Bare()}),
    Ck.Ids(),
    Equal.cong(F.Fix, Sh.Ids, x => F.Fix.ids(x), Ck.Fix(n, n, more, Bare()),
      F.Fix{Ck.Code(), n, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), n, more, Bare()},
      St.fix.open(n, n, more, Bare())),
    fix.ids.of(Ck.Code(), n, Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), n, more, Bare()))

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
    F.Lane.at(Ck.Fix(n, n, more, Bare()), St.Vals(), St.Made(n, more), b, code, end, left) : Ln.Lane}:
  lane.made(Ck.Fix(n, n, more, Bare()), Mm.Self{n, 0n, Mm.Clock.new()}, S.Made.nx(28n, Ck.First()),
    S.Made.vals(28n, St.Var0(), Ck.First(), Tr.Tree.none{}), St.Vals(),
    S.Made.vt(28n, Ck.First(), St.Input(n, more)), St.Made(n, more), b, code, end, left,
    fix.me(n, more), fix.nx(n, more), vals.open(), made.vt.open(n, more))

def clear.open(+n: U32, +more: List<&2, Sx.Val>) -> {S.Cleared(S.Made.ss(28n, Ck.First()), St.Made(n, more)) == St.Clear(n, more) : F.Vals()}:
  {==}

def begin.at.open(+n: U32, +more: List<&2, Sx.Val>, +r: Nat, +ids: Sh.Ids, +l: U32, +v0: U32) ->
  {Begin.at(n, more, r, ids, l, v0) ==
    Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{St.Input(n, more), Ck.First()}, Nil{}, l,
      Tt.Vars.make(28n, v0, Tt.Vars.clear(28n, v0, Sh.Ids.const(ids, 0), Test.code(ids, U32.inc(l)))),
      Test.end(U32.inc(l)), None{}, Nat.add(28n, Nat.add(28n, 3n+Nat.add(12n, r)))} : Ln.Lane}:
  {==}

def input.has(+f: F.Fix, +vals: F.Vals(), h: F.Input(f, vals)) -> F.Has(f, vals, 12, Sp.Var(12, Tt.Ty.three())):
  match h:
    case (a, _):
      a

def first.steps.go(+n: U32, +more: List<&2, Sx.Val>, +r: Nat, +f: F.Fix, +tc: List<&2, Sx.Ins>, +te: Sx.Term, +clr: List<&2, Sx.Ins>, +p2: Nat, +p1: Nat,
  h28: {Steps(28n, F.Fix.c(f), Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{St.Input(n, more), Ck.First()}, Nil{}, Ck.Label(), Tt.Vars.make(28n, St.Var0(), clr), te, None{}, Nat.add(28n, p1)}) ==
    F.Lane.at(f, St.Vals(), St.Made(n, more), Ck.Label(), clr, te, p1) : Ln.Lane},
  h56: {Steps(28n, F.Fix.c(f), F.Lane.at(f, St.Vals(), St.Made(n, more), Ck.Label(), clr, te, p1)) ==
    F.Lane.at(f, St.Vals(), St.Clear(n, more), Ck.Label(), tc, te, p2) : Ln.Lane},
  h59: {Steps(3n, F.Fix.c(f), F.Lane.at(f, St.Vals(), St.Clear(n, more), Ck.Label(), tc, te, p2)) ==
    F.Lane.at(f, Test.vals(St.Vals(), U32.inc(Ck.Label()), n, more), St.Clear(n, more), Ck.Label(), Nil{}, te, Nat.add(12n, r)) : Ln.Lane},
  ec: {F.Fix.c(f) == Ck.Code() : Ln.Code}) ->
  {Steps(59n, Ck.Code(), Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{St.Input(n, more), Ck.First()}, Nil{}, Ck.Label(), Tt.Vars.make(28n, St.Var0(), clr), te, None{}, Nat.add(28n, p1)}) ==
    F.Lane.at(f, Test.vals(St.Vals(), U32.inc(Ck.Label()), n, more), St.Clear(n, more), Ck.Label(), Nil{}, te, Nat.add(12n, r)) : Ln.Lane}:
  steps.code(59n, F.Fix.c(f), Ck.Code(),
    Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{St.Input(n, more), Ck.First()}, Nil{}, Ck.Label(), Tt.Vars.make(28n, St.Var0(), clr), te, None{}, Nat.add(28n, p1)},
    F.Lane.at(f, Test.vals(St.Vals(), U32.inc(Ck.Label()), n, more), St.Clear(n, more), Ck.Label(), Nil{}, te, Nat.add(12n, r)),
    ec,
    steps.three(F.Fix.c(f),
      Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{St.Input(n, more), Ck.First()}, Nil{}, Ck.Label(), Tt.Vars.make(28n, St.Var0(), clr), te, None{}, Nat.add(28n, p1)},
      F.Lane.at(f, St.Vals(), St.Made(n, more), Ck.Label(), clr, te, p1),
      F.Lane.at(f, St.Vals(), St.Clear(n, more), Ck.Label(), tc, te, p2),
      F.Lane.at(f, Test.vals(St.Vals(), U32.inc(Ck.Label()), n, more), St.Clear(n, more), Ck.Label(), Nil{}, te, Nat.add(12n, r)),
      h28, h56, h59))

def first.steps.at(+n: U32, +more: List<&2, Sx.Val>, +r: Nat) ->
  {Steps(59n, Ck.Code(), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0())) ==
    F.Lane.at(Ck.Fix(n, n, more, Bare()), Test.vals(St.Vals(), U32.inc(Ck.Label()), n, more), St.Clear(n, more), Ck.Label(), Nil{}, Test.end(U32.inc(Ck.Label())), Nat.add(12n, r)) : Ln.Lane}:
  Equal.trans(Ln.Lane,
    Steps(59n, Ck.Code(), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0())),
    Steps(59n, Ck.Code(), Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{St.Input(n, more), Ck.First()}, Nil{}, Ck.Label(),
      Tt.Vars.make(28n, St.Var0(), Tt.Vars.clear(28n, St.Var0(), Sh.Ids.const(Ck.Ids(), 0), Test.code(Ck.Ids(), U32.inc(Ck.Label())))),
      Test.end(U32.inc(Ck.Label())), None{}, Nat.add(28n, Nat.add(28n, 3n+Nat.add(12n, r)))}),
    F.Lane.at(Ck.Fix(n, n, more, Bare()), Test.vals(St.Vals(), U32.inc(Ck.Label()), n, more), St.Clear(n, more), Ck.Label(), Nil{}, Test.end(U32.inc(Ck.Label())), Nat.add(12n, r)),
    Equal.cong(Ln.Lane, Ln.Lane, x => Steps(59n, Ck.Code(), x),
      Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0()),
      Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{St.Input(n, more), Ck.First()}, Nil{}, Ck.Label(),
        Tt.Vars.make(28n, St.Var0(), Tt.Vars.clear(28n, St.Var0(), Sh.Ids.const(Ck.Ids(), 0), Test.code(Ck.Ids(), U32.inc(Ck.Label())))),
        Test.end(U32.inc(Ck.Label())), None{}, Nat.add(28n, Nat.add(28n, 3n+Nat.add(12n, r)))},
      begin.at.open(n, more, r, Ck.Ids(), Ck.Label(), St.Var0())),
    first.steps.go(n, more, r, Ck.Fix(n, n, more, Bare()), Test.code(Ck.Ids(), U32.inc(Ck.Label())), Test.end(U32.inc(Ck.Label())),
      Tt.Vars.clear(28n, St.Var0(), Sh.Ids.const(Ck.Ids(), 0), Test.code(Ck.Ids(), U32.inc(Ck.Label()))),
      3n+Nat.add(12n, r), Nat.add(28n, 3n+Nat.add(12n, r)),
      Equal.trans(Ln.Lane,
        Steps(28n, F.Fix.c(Ck.Fix(n, n, more, Bare())), Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{St.Input(n, more), Ck.First()}, Nil{}, Ck.Label(),
          Tt.Vars.make(28n, St.Var0(), Tt.Vars.clear(28n, St.Var0(), Sh.Ids.const(Ck.Ids(), 0), Test.code(Ck.Ids(), U32.inc(Ck.Label())))),
          Test.end(U32.inc(Ck.Label())), None{}, Nat.add(28n, Nat.add(28n, 3n+Nat.add(12n, r)))}),
        Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, S.Made.vals(28n, St.Var0(), Ck.First(), Tr.Tree.none{}), Ln.Vars{S.Made.vt(28n, Ck.First(), St.Input(n, more)), S.Made.nx(28n, Ck.First())}, Nil{}, Ck.Label(),
          Tt.Vars.clear(28n, St.Var0(), Sh.Ids.const(Ck.Ids(), 0), Test.code(Ck.Ids(), U32.inc(Ck.Label()))), Test.end(U32.inc(Ck.Label())), None{}, Nat.add(28n, 3n+Nat.add(12n, r))},
        F.Lane.at(Ck.Fix(n, n, more, Bare()), St.Vals(), St.Made(n, more), Ck.Label(),
          Tt.Vars.clear(28n, St.Var0(), Sh.Ids.const(Ck.Ids(), 0), Test.code(Ck.Ids(), U32.inc(Ck.Label()))), Test.end(U32.inc(Ck.Label())), Nat.add(28n, 3n+Nat.add(12n, r))),
        steps.make(28n, Mm.Self{n, 0n, Mm.Clock.new()}, F.Fix.c(Ck.Fix(n, n, more, Bare())), St.Var0(), Ck.First(), Tr.Tree.none{}, St.Input(n, more), Ck.Label(),
          Tt.Vars.clear(28n, St.Var0(), Sh.Ids.const(Ck.Ids(), 0), Test.code(Ck.Ids(), U32.inc(Ck.Label()))), Test.end(U32.inc(Ck.Label())), Nat.add(28n, 3n+Nat.add(12n, r))),
        made.eq(n, more, Ck.Label(), Tt.Vars.clear(28n, St.Var0(), Sh.Ids.const(Ck.Ids(), 0), Test.code(Ck.Ids(), U32.inc(Ck.Label()))), Test.end(U32.inc(Ck.Label())), Nat.add(28n, 3n+Nat.add(12n, r)))),
      Equal.trans(Ln.Lane,
        Steps(28n, F.Fix.c(Ck.Fix(n, n, more, Bare())), F.Lane.at(Ck.Fix(n, n, more, Bare()), St.Vals(), St.Made(n, more), Ck.Label(),
          Tt.Vars.clear(28n, St.Var0(), Sh.Ids.const(Ck.Ids(), 0), Test.code(Ck.Ids(), U32.inc(Ck.Label()))), Test.end(U32.inc(Ck.Label())), Nat.add(28n, 3n+Nat.add(12n, r)))),
        F.Lane.at(Ck.Fix(n, n, more, Bare()), St.Vals(), S.Cleared(S.Made.ss(28n, Ck.First()), St.Made(n, more)), Ck.Label(),
          Test.code(Ck.Ids(), U32.inc(Ck.Label())), Test.end(U32.inc(Ck.Label())), 3n+Nat.add(12n, r)),
        F.Lane.at(Ck.Fix(n, n, more, Bare()), St.Vals(), St.Clear(n, more), Ck.Label(),
          Test.code(Ck.Ids(), U32.inc(Ck.Label())), Test.end(U32.inc(Ck.Label())), 3n+Nat.add(12n, r)),
        steps.clear.n(S.Made.ss(28n, Ck.First()), 28n, count.ss(Unit{}), Ck.Fix(n, n, more, Bare()), St.Var0(), Sh.Ids.const(Ck.Ids(), 0), St.Vals(), St.Made(n, more), Ck.Label(),
          Test.code(Ck.Ids(), U32.inc(Ck.Label())), Test.end(U32.inc(Ck.Label())), 3n+Nat.add(12n, r),
          St.zero(n, n, more, Bare()), St.ready(n, n, more, Bare())),
        Equal.cong(F.Vals(), Ln.Lane, vt => F.Lane.at(Ck.Fix(n, n, more, Bare()), St.Vals(), vt, Ck.Label(), Test.code(Ck.Ids(), U32.inc(Ck.Label())), Test.end(U32.inc(Ck.Label())), 3n+Nat.add(12n, r)),
          S.Cleared(S.Made.ss(28n, Ck.First()), St.Made(n, more)), St.Clear(n, more), clear.open(n, more))),
      steps.test(Ck.Fix(n, n, more, Bare()), St.Vals(), St.Clear(n, more), Ck.Label(), U32.inc(Ck.Label()), Ck.Ids(), n, more, Nat.add(12n, r),
        input.has(Ck.Fix(n, n, more, Bare()), St.Vals(), St.input(n, n, more, Bare())),
        St.number(n, more), St.zero(n, n, more, Bare()), neq.one(Unit{}), neq.two(Unit{})),
      St.fix.c(n, n, more, Bare())))

def first.steps(+n: U32, +more: List<&2, Sx.Val>, +r: Nat) ->
  {Steps(59n, Ck.Code(), Begin(n, more, Nat.add(71n, r))) ==
    F.Lane.at(Ck.Fix(n, n, more, Bare()), Test.vals(St.Vals(), U32.inc(Ck.Label()), n, more), St.Clear(n, more), Ck.Label(), Nil{}, Test.end(U32.inc(Ck.Label())), Nat.add(12n, r)) : Ln.Lane}:
  Equal.trans(Ln.Lane, Steps(59n, Ck.Code(), Begin(n, more, Nat.add(71n, r))), Steps(59n, Ck.Code(), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0())),
    F.Lane.at(Ck.Fix(n, n, more, Bare()), Test.vals(St.Vals(), U32.inc(Ck.Label()), n, more), St.Clear(n, more), Ck.Label(), Nil{}, Test.end(U32.inc(Ck.Label())), Nat.add(12n, r)),
    Equal.cong(Ln.Lane, Ln.Lane, l => Steps(59n, Ck.Code(), l), Begin(n, more, Nat.add(71n, r)), Begin.at(n, more, r, Ck.Ids(), Ck.Label(), St.Var0()), begin.eq(n, more, r)),
    first.steps.at(n, more, r))

def one.open(+n: U32, +more: List<&2, Sx.Val>, +r: Nat, +b: Bool) ->
  {One(n, more, r, b) == With(Steps(59n, Ck.Code(), Begin(n, more, Nat.add(71n, r))), b) : Ln.Lane}:
  {==}

def One.vals(+vals: F.Vals(), +l: U32, +n: U32, +more: List<&2, Sx.Val>) -> F.Vals():
  Tr.Tree.set(Sx.Val, Test.vals(vals, U32.inc(l), n, more), U32.add(U32.inc(U32.inc(U32.inc(l))), 3), Sx.Val.bool{True{}})

def with.one(+f: F.Fix, +vals: F.Vals(), +vt: F.Vals(), +l: U32, +n: U32, +more: List<&2, Sx.Val>, +left: Nat) ->
  {With(F.Lane.at(f, Test.vals(vals, U32.inc(l), n, more), vt, l, Nil{}, Test.end(U32.inc(l)), left), True{}) ==
    F.Lane.at(f, One.vals(vals, l, n, more), vt, l, Nil{}, Test.end(U32.inc(l)), left) : Ln.Lane}:
  with.cond(f, Test.vals(vals, U32.inc(l), n, more), vt, l, Nil{},
    U32.add(U32.inc(U32.inc(U32.inc(l))), 3), U32.add(U32.inc(U32.inc(U32.inc(l))), 1), U32.add(U32.inc(U32.inc(U32.inc(l))), 2),
    left, True{})

def cong.with(+l1: Ln.Lane, +l2: Ln.Lane, +b: Bool, e: {l1 == l2 : Ln.Lane}) -> {With(l1, b) == With(l2, b) : Ln.Lane}:
  Equal.cong(Ln.Lane, Ln.Lane, l => With(l, b), l1, l2, e)

def one.eq(+n: U32, +more: List<&2, Sx.Val>, +r: Nat) ->
  {One(n, more, r, True{}) ==
    F.Lane.at(Ck.Fix(n, n, more, Bare()), One.vals(St.Vals(), Ck.Label(), n, more), St.Clear(n, more), Ck.Label(), Nil{}, Test.end(U32.inc(Ck.Label())), Nat.add(12n, r)) : Ln.Lane}:
  Equal.trans(Ln.Lane, One(n, more, r, True{}), With(Steps(59n, Ck.Code(), Begin(n, more, Nat.add(71n, r))), True{}),
    F.Lane.at(Ck.Fix(n, n, more, Bare()), One.vals(St.Vals(), Ck.Label(), n, more), St.Clear(n, more), Ck.Label(), Nil{}, Test.end(U32.inc(Ck.Label())), Nat.add(12n, r)),
    one.open(n, more, r, True{}),
    Equal.trans(Ln.Lane, With(Steps(59n, Ck.Code(), Begin(n, more, Nat.add(71n, r))), True{}),
      With(F.Lane.at(Ck.Fix(n, n, more, Bare()), Test.vals(St.Vals(), U32.inc(Ck.Label()), n, more), St.Clear(n, more), Ck.Label(), Nil{}, Test.end(U32.inc(Ck.Label())), Nat.add(12n, r)), True{}),
      F.Lane.at(Ck.Fix(n, n, more, Bare()), One.vals(St.Vals(), Ck.Label(), n, more), St.Clear(n, more), Ck.Label(), Nil{}, Test.end(U32.inc(Ck.Label())), Nat.add(12n, r)),
      cong.with(Steps(59n, Ck.Code(), Begin(n, more, Nat.add(71n, r))),
        F.Lane.at(Ck.Fix(n, n, more, Bare()), Test.vals(St.Vals(), U32.inc(Ck.Label()), n, more), St.Clear(n, more), Ck.Label(), Nil{}, Test.end(U32.inc(Ck.Label())), Nat.add(12n, r)),
        True{}, first.steps(n, more, r)),
      with.one(Ck.Fix(n, n, more, Bare()), St.Vals(), St.Clear(n, more), Ck.Label(), n, more, Nat.add(12n, r))))

# Stage 2 & 3: the 9 steps to Two, and the last 3 quiet steps
# -----------------------------------------------------------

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

def placed.if.yes(+f: F.Fix, +e: Sh.Code, +n: U32, +end: Tt.Tail, +rest: List<&2, Sx.Block>,
  pl: C.Placed(Tt.Code.blocks(Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, e, Sh.Code.end{}}, F.Fix.ids(f), n, 0, 0, end, rest), f)) ->
  J.Block.at(f, U32.add(U32.inc(U32.inc(n)), 1), Tt.Tail.goto(U32.inc(U32.inc(n)))):
  C.placed.head(f, U32.add(U32.inc(U32.inc(n)), 1), Tt.Tail.goto(U32.inc(U32.inc(n))),
    Con{Tt.Tail.block(U32.add(U32.inc(U32.inc(n)), 2), Tt.Code.body(e, F.Fix.ids(f), U32.add(U32.inc(U32.inc(n)), 4), Tt.Tail.goto(U32.inc(U32.inc(n))))),
      Tt.Code.blocks(e, F.Fix.ids(f), U32.add(U32.inc(U32.inc(n)), 4), 0, 0, Tt.Tail.goto(U32.inc(U32.inc(n))), Con{Tt.Tail.block(U32.inc(U32.inc(n)), end), rest})}, pl)

def placed.if.after(+f: F.Fix, +e: Sh.Code, +n: U32, +end: Tt.Tail, +rest: List<&2, Sx.Block>,
  pl: C.Placed(Tt.Code.blocks(Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, e, Sh.Code.end{}}, F.Fix.ids(f), n, 0, 0, end, rest), f)) ->
  C.Placed(Con{Tt.Tail.block(U32.inc(U32.inc(n)), end), rest}, f):
  C.placed.rest(e, f, U32.add(U32.inc(U32.inc(n)), 4), 0, 0, Tt.Tail.goto(U32.inc(U32.inc(n))), Con{Tt.Tail.block(U32.inc(U32.inc(n)), end), rest},
    C.placed.next(f, Tt.Tail.block(U32.add(U32.inc(U32.inc(n)), 2), Tt.Code.body(e, F.Fix.ids(f), U32.add(U32.inc(U32.inc(n)), 4), Tt.Tail.goto(U32.inc(U32.inc(n))))),
      Tt.Code.blocks(e, F.Fix.ids(f), U32.add(U32.inc(U32.inc(n)), 4), 0, 0, Tt.Tail.goto(U32.inc(U32.inc(n))), Con{Tt.Tail.block(U32.inc(U32.inc(n)), end), rest}),
      C.placed.next(f, Tt.Tail.block(U32.add(U32.inc(U32.inc(n)), 1), Tt.Tail.goto(U32.inc(U32.inc(n)))),
        Con{Tt.Tail.block(U32.add(U32.inc(U32.inc(n)), 2), Tt.Code.body(e, F.Fix.ids(f), U32.add(U32.inc(U32.inc(n)), 4), Tt.Tail.goto(U32.inc(U32.inc(n))))),
          Tt.Code.blocks(e, F.Fix.ids(f), U32.add(U32.inc(U32.inc(n)), 4), 0, 0, Tt.Tail.goto(U32.inc(U32.inc(n))), Con{Tt.Tail.block(U32.inc(U32.inc(n)), end), rest})}, pl)))

def placed.loop.head(+f: F.Fix, +sb: Sh.Code, +h0: U32, +rest: List<&2, Sx.Block>,
  pl: C.Placed(Lo.Loop.blocks(Sh.Exp.var{0}, sb, F.Fix.ids(f), h0, rest), f)) ->
  J.Block.at(f, h0, Lo.Head(Sh.Exp.var{0}, F.Fix.ids(f), h0)):
  C.placed.head(f, h0, Lo.Head(Sh.Exp.var{0}, F.Fix.ids(f), h0),
    Con{Tt.Tail.block(U32.add(h0, 1), Tt.Code.body(sb, F.Fix.ids(f), U32.inc(U32.inc(U32.add(h0, 4))), Tt.Tail.goto(U32.add(h0, 2)))),
      Tt.Code.blocks(sb, F.Fix.ids(f), U32.inc(U32.inc(U32.add(h0, 4))), 0, 0, Tt.Tail.goto(U32.add(h0, 2)), Con{Tt.Tail.block(U32.add(h0, 2), Tt.Tail.goto(h0)), rest})}, pl)

def placed.loop.after(+f: F.Fix, +sb: Sh.Code, +h0: U32, +rest: List<&2, Sx.Block>,
  pl: C.Placed(Lo.Loop.blocks(Sh.Exp.var{0}, sb, F.Fix.ids(f), h0, rest), f)) ->
  C.Placed(rest, f):
  C.placed.next(f, Tt.Tail.block(U32.add(h0, 2), Tt.Tail.goto(h0)), rest,
    C.placed.rest(sb, f, U32.inc(U32.inc(U32.add(h0, 4))), 0, 0, Tt.Tail.goto(U32.add(h0, 2)), Con{Tt.Tail.block(U32.add(h0, 2), Tt.Tail.goto(h0)), rest},
      C.placed.next(f, Tt.Tail.block(U32.add(h0, 1), Tt.Code.body(sb, F.Fix.ids(f), U32.inc(U32.inc(U32.add(h0, 4))), Tt.Tail.goto(U32.add(h0, 2)))),
        Tt.Code.blocks(sb, F.Fix.ids(f), U32.inc(U32.inc(U32.add(h0, 4))), 0, 0, Tt.Tail.goto(U32.add(h0, 2)), Con{Tt.Tail.block(U32.add(h0, 2), Tt.Tail.goto(h0)), rest}),
        C.placed.next(f, Tt.Tail.block(h0, Lo.Head(Sh.Exp.var{0}, F.Fix.ids(f), h0)),
          Con{Tt.Tail.block(U32.add(h0, 1), Tt.Code.body(sb, F.Fix.ids(f), U32.inc(U32.inc(U32.add(h0, 4))), Tt.Tail.goto(U32.add(h0, 2)))),
            Tt.Code.blocks(sb, F.Fix.ids(f), U32.inc(U32.inc(U32.add(h0, 4))), 0, 0, Tt.Tail.goto(U32.add(h0, 2)), Con{Tt.Tail.block(U32.add(h0, 2), Tt.Tail.goto(h0)), rest})}, pl))))

def Loop.vals(+vals: F.Vals(), +h0: U32) -> F.Vals():
  Tr.Tree.set(Sx.Val, Tr.Tree.set(Sx.Val, vals, U32.add(h0, 4), Sp.Lit(0)), U32.inc(U32.add(h0, 4)), Sx.Val.bool{False{}})

def keep.two(+f: F.Fix, +vals: F.Vals(), +k1: U32, +v1: Sx.Val, +k2: U32, +v2: Sx.Val, +x: U32, +w: Sx.Val,
  h: F.Has(f, vals, x, w), e1: {U32.is_eq(x, k1) == False{} : Bool}, e2: {U32.is_eq(x, k2) == False{} : Bool}) ->
  F.Has(f, Tr.Tree.set(Sx.Val, Tr.Tree.set(Sx.Val, vals, k1, v1), k2, v2), x, w):
  F.keep(f, Tr.Tree.set(Sx.Val, vals, k1, v1), k2, v2, x, w, F.keep(f, vals, k1, v1, x, w, h, e1), e2)

def keep.one(+f: F.Fix, +vals: F.Vals(), +l: U32, +n: U32, +more: List<&2, Sx.Val>, +x: U32, +w: Sx.Val,
  h: F.Has(f, vals, x, w),
  e1: {U32.is_eq(x, U32.inc(l)) == False{} : Bool},
  e2: {U32.is_eq(x, U32.inc(U32.inc(l))) == False{} : Bool},
  +e3: {U32.is_eq(x, U32.add(U32.inc(U32.inc(U32.inc(l))), 3)) == False{} : Bool}) ->
  F.Has(f, One.vals(vals, l, n, more), x, w):
  F.keep(f, Test.vals(vals, U32.inc(l), n, more), U32.add(U32.inc(U32.inc(U32.inc(l))), 3), Sx.Val.bool{True{}}, x, w,
    F.keep(f, Tr.Tree.set(Sx.Val, Tr.Tree.set(Sx.Val, vals, U32.inc(l), St.Number(n, more)), U32.inc(U32.inc(l)), Sp.Lit(n)), U32.add(U32.inc(U32.inc(U32.inc(l))), 3), Sx.Val.bool{Other(n)}, x, w,
      keep.two(f, vals, U32.inc(l), St.Number(n, more), U32.inc(U32.inc(l)), Sp.Lit(n), x, w, h, e1, e2), e3), e3)

def steps.to.loop(+f: F.Fix, +vals: F.Vals(), +vt: F.Vals(), +l: U32, +la: U32, +lc: U32, +h0: U32, +ids: Sh.Ids, +r: Nat,
  +hx: F.Has(f, vals, lc, Sx.Val.bool{True{}}),
  +b1: J.Block.at(f, U32.add(la, 1), Tt.Tail.goto(la)),
  +b2: J.Block.at(f, la, Tt.Tail.goto(h0)),
  +b3: J.Block.at(f, h0, Lo.Head(Sh.Exp.var{0}, ids, h0))) ->
  {Steps(3n, F.Fix.c(f), F.Lane.at(f, vals, vt, l, Nil{}, Sx.Term.cond{lc, U32.add(la, 1), U32.add(la, 2)}, 12n+r)) ==
    F.Lane.at(f, vals, vt, h0, Tt.Tail.code(Lo.Head(Sh.Exp.var{0}, ids, h0)), Tt.Tail.end(Lo.Head(Sh.Exp.var{0}, ids, h0)), 9n+r) : Ln.Lane}:
  steps.one(2n, F.Fix.c(f),
    F.Lane.at(f, vals, vt, l, Nil{}, Sx.Term.cond{lc, U32.add(la, 1), U32.add(la, 2)}, 12n+r),
    F.Lane.at(f, vals, vt, U32.add(la, 1), Nil{}, Sx.Term.branch{la}, 11n+r),
    F.Lane.at(f, vals, vt, h0, Tt.Tail.code(Lo.Head(Sh.Exp.var{0}, ids, h0)), Tt.Tail.end(Lo.Head(Sh.Exp.var{0}, ids, h0)), 9n+r),
    next.cond(f, vals, vt, l, lc, U32.add(la, 1), U32.add(la, 2), True{}, Tt.Tail.goto(la), 11n+r, hx, b1),
    steps.one(1n, F.Fix.c(f),
      F.Lane.at(f, vals, vt, U32.add(la, 1), Nil{}, Sx.Term.branch{la}, 11n+r),
      F.Lane.at(f, vals, vt, la, Nil{}, Sx.Term.branch{h0}, 10n+r),
      F.Lane.at(f, vals, vt, h0, Tt.Tail.code(Lo.Head(Sh.Exp.var{0}, ids, h0)), Tt.Tail.end(Lo.Head(Sh.Exp.var{0}, ids, h0)), 9n+r),
      next.goto(f, vals, vt, U32.add(la, 1), la, Tt.Tail.goto(h0), 10n+r, b2),
      next.goto(f, vals, vt, la, h0, Lo.Head(Sh.Exp.var{0}, ids, h0), 9n+r, b3)))

def steps.loop.exit(+f: F.Fix, +vals: F.Vals(), +vt: F.Vals(), +h0: U32, +ids: Sh.Ids, +zt: Tt.Tail, +r: Nat,
  +hv0: F.Has(f, vals, Sh.Ids.var(ids, 0), Sp.Var(Ck.First(), Tt.Ty.word())),
  +hs0: {Tr.Tree.get(Sx.Val, vt, Ck.First()) == Some{Sp.Lit(0)} : Maybe<&2, Sx.Val>},
  +hz: F.Has(f, vals, Sh.Ids.const(ids, 0), Sp.Lit(0)),
  +ez4: {U32.is_eq(Sh.Ids.const(ids, 0), U32.add(h0, 4)) == False{} : Bool},
  +b4: J.Block.at(f, U32.add(h0, 3), zt)) ->
  {Steps(3n, F.Fix.c(f), F.Lane.at(f, vals, vt, h0, Tt.Tail.code(Lo.Head(Sh.Exp.var{0}, ids, h0)), Tt.Tail.end(Lo.Head(Sh.Exp.var{0}, ids, h0)), 9n+r)) ==
    F.Lane.at(f, Loop.vals(vals, h0), vt, U32.add(h0, 3), Tt.Tail.code(zt), Tt.Tail.end(zt), 6n+r) : Ln.Lane}:
  steps.one(2n, F.Fix.c(f),
    F.Lane.at(f, vals, vt, h0, Tt.Tail.code(Lo.Head(Sh.Exp.var{0}, ids, h0)), Tt.Tail.end(Lo.Head(Sh.Exp.var{0}, ids, h0)), 9n+r),
    F.Lane.at(f, Tr.Tree.set(Sx.Val, vals, U32.add(h0, 4), Sp.Lit(0)), vt, h0, [Tt.Test.ins(U32.add(h0, 4), ids, U32.inc(U32.add(h0, 4)))], Sx.Term.cond{U32.inc(U32.add(h0, 4)), U32.add(h0, 1), U32.add(h0, 3)}, 8n+r),
    F.Lane.at(f, Loop.vals(vals, h0), vt, U32.add(h0, 3), Tt.Tail.code(zt), Tt.Tail.end(zt), 6n+r),
    next.load(f, vals, vt, h0, U32.add(h0, 4), Tt.Ty.word(), Sh.Ids.var(ids, 0), Ck.First(), Tt.Ty.word(), Sp.Lit(0),
      [Tt.Test.ins(U32.add(h0, 4), ids, U32.inc(U32.add(h0, 4)))], Sx.Term.cond{U32.inc(U32.add(h0, 4)), U32.add(h0, 1), U32.add(h0, 3)}, 8n+r, hv0, hs0),
    steps.one(1n, F.Fix.c(f),
      F.Lane.at(f, Tr.Tree.set(Sx.Val, vals, U32.add(h0, 4), Sp.Lit(0)), vt, h0, [Tt.Test.ins(U32.add(h0, 4), ids, U32.inc(U32.add(h0, 4)))], Sx.Term.cond{U32.inc(U32.add(h0, 4)), U32.add(h0, 1), U32.add(h0, 3)}, 8n+r),
      F.Lane.at(f, Loop.vals(vals, h0), vt, h0, Nil{}, Sx.Term.cond{U32.inc(U32.add(h0, 4)), U32.add(h0, 1), U32.add(h0, 3)}, 7n+r),
      F.Lane.at(f, Loop.vals(vals, h0), vt, U32.add(h0, 3), Tt.Tail.code(zt), Tt.Tail.end(zt), 6n+r),
      next.pure(f, Tr.Tree.set(Sx.Val, vals, U32.add(h0, 4), Sp.Lit(0)), vt, h0, U32.inc(U32.add(h0, 4)), Tt.Ty.bool(), Sx.Opc.INotEqual{}, [U32.add(h0, 4), Sh.Ids.const(ids, 0)], Nil{}, Nil{},
        Sx.Term.cond{U32.inc(U32.add(h0, 4)), U32.add(h0, 1), U32.add(h0, 3)}, 7n+r, [Sp.Lit(0), Sp.Lit(0)], Sx.Val.bool{False{}},
        Sp.values.two(F.Lane.at(f, Tr.Tree.set(Sx.Val, vals, U32.add(h0, 4), Sp.Lit(0)), vt, h0, Nil{}, Sx.Term.cond{U32.inc(U32.add(h0, 4)), U32.add(h0, 1), U32.add(h0, 3)}, 7n+r), F.Fix.c(f),
          U32.add(h0, 4), Sh.Ids.const(ids, 0), Sp.Lit(0), Sp.Lit(0),
          F.has.new(f, vals, U32.add(h0, 4), Sp.Lit(0)),
          F.keep(f, vals, U32.add(h0, 4), Sp.Lit(0), Sh.Ids.const(ids, 0), Sp.Lit(0), hz, ez4)), {==}),
      next.cond(f, Loop.vals(vals, h0), vt, h0, U32.inc(U32.add(h0, 4)), U32.add(h0, 1), U32.add(h0, 3), False{}, zt, 6n+r,
        F.has.new(f, Tr.Tree.set(Sx.Val, vals, U32.add(h0, 4), Sp.Lit(0)), U32.inc(U32.add(h0, 4)), Sx.Val.bool{False{}}), b4)))

def quiet.last(+f: F.Fix, +vals: F.Vals(), +vt: F.Vals(), +blk: U32, +lz: U32, +r: Nat,
  +b5: J.Block.at(f, U32.add(lz, 1), Tt.Tail.goto(lz)),
  +b6: J.Block.at(f, lz, Tt.Tail.leave())) ->
  Od.Quiet(3n, F.Fix.c(f), F.Lane.at(f, Tr.Tree.set(Sx.Val, vals, U32.add(lz, 3), Sx.Val.bool{True{}}), vt, blk, Nil{}, Sx.Term.cond{U32.add(lz, 3), U32.add(lz, 1), U32.add(lz, 2)}, 3n+r)):
  quiet.cond(2n, f, Tr.Tree.set(Sx.Val, vals, U32.add(lz, 3), Sx.Val.bool{True{}}), vt, blk, U32.add(lz, 3), U32.add(lz, 1), U32.add(lz, 2), True{}, Tt.Tail.goto(lz), 2n+r,
    F.has.new(f, vals, U32.add(lz, 3), Sx.Val.bool{True{}}), b5,
    quiet.goto(1n, f, Tr.Tree.set(Sx.Val, vals, U32.add(lz, 3), Sx.Val.bool{True{}}), vt, U32.add(lz, 1), lz, Tt.Tail.leave(), 1n+r, b6,
      quiet.leave(f, Tr.Tree.set(Sx.Val, vals, U32.add(lz, 3), Sx.Val.bool{True{}}), vt, lz, r)))

def last.with(+f: F.Fix, +vals: F.Vals(), +vt: F.Vals(), +l: U32, +h0: U32, +nc: U32, +n: U32, +more: List<&2, Sx.Val>, +r: Nat,
  +hv0: F.Has(f, One.vals(vals, l, n, more), Sh.Ids.var(F.Fix.ids(f), 0), Sp.Var(Ck.First(), Tt.Ty.word())),
  +hs0: {Tr.Tree.get(Sx.Val, vt, Ck.First()) == Some{Sp.Lit(0)} : Maybe<&2, Sx.Val>},
  +hz: F.Has(f, One.vals(vals, l, n, more), Sh.Ids.const(F.Fix.ids(f), 0), Sp.Lit(0)),
  +hi: F.Has(f, One.vals(vals, l, n, more), 12, Sp.Var(12, Tt.Ty.three())),
  +hn: {Tr.Tree.get(Sx.Val, vt, 12) == Some{St.Number(n, more)} : Maybe<&2, Sx.Val>},
  +ez4: {U32.is_eq(Sh.Ids.const(F.Fix.ids(f), 0), U32.add(h0, 4)) == False{} : Bool},
  +ez5: {U32.is_eq(Sh.Ids.const(F.Fix.ids(f), 0), U32.inc(U32.add(h0, 4))) == False{} : Bool},
  +ez6: {U32.is_eq(Sh.Ids.const(F.Fix.ids(f), 0), nc) == False{} : Bool},
  +ez7: {U32.is_eq(Sh.Ids.const(F.Fix.ids(f), 0), U32.inc(nc)) == False{} : Bool},
  +ei4: {U32.is_eq(12, U32.add(h0, 4)) == False{} : Bool},
  +ei5: {U32.is_eq(12, U32.inc(U32.add(h0, 4))) == False{} : Bool},
  +b1: J.Block.at(f, U32.add(U32.inc(U32.inc(U32.inc(l))), 1), Tt.Tail.goto(U32.inc(U32.inc(U32.inc(l))))),
  +b2: J.Block.at(f, U32.inc(U32.inc(U32.inc(l))), Tt.Tail.goto(h0)),
  +b3: J.Block.at(f, h0, Lo.Head(Sh.Exp.var{0}, F.Fix.ids(f), h0)),
  +b4: J.Block.at(f, U32.add(h0, 3), Test.tail(F.Fix.ids(f), nc)),
  +b5: J.Block.at(f, U32.add(U32.inc(U32.inc(nc)), 1), Tt.Tail.goto(U32.inc(U32.inc(nc)))),
  +b6: J.Block.at(f, U32.inc(U32.inc(nc)), Tt.Tail.leave())) ->
  Od.Quiet(3n, F.Fix.c(f), With(Steps(9n, F.Fix.c(f), F.Lane.at(f, One.vals(vals, l, n, more), vt, l, Nil{}, Test.end(U32.inc(l)), Nat.add(12n, r))), True{})):
  quiet.lane(3n, F.Fix.c(f),
    With(Steps(9n, F.Fix.c(f), F.Lane.at(f, One.vals(vals, l, n, more), vt, l, Nil{}, Test.end(U32.inc(l)), Nat.add(12n, r))), True{}),
    F.Lane.at(f, Tr.Tree.set(Sx.Val, Test.vals(Loop.vals(One.vals(vals, l, n, more), h0), nc, n, more), U32.add(U32.inc(U32.inc(nc)), 3), Sx.Val.bool{True{}}), vt, U32.add(h0, 3), Nil{}, Test.end(nc), 3n+r),
    Equal.trans(Ln.Lane,
      With(Steps(9n, F.Fix.c(f), F.Lane.at(f, One.vals(vals, l, n, more), vt, l, Nil{}, Test.end(U32.inc(l)), Nat.add(12n, r))), True{}),
      With(F.Lane.at(f, Test.vals(Loop.vals(One.vals(vals, l, n, more), h0), nc, n, more), vt, U32.add(h0, 3), Nil{}, Test.end(nc), 3n+r), True{}),
      F.Lane.at(f, Tr.Tree.set(Sx.Val, Test.vals(Loop.vals(One.vals(vals, l, n, more), h0), nc, n, more), U32.add(U32.inc(U32.inc(nc)), 3), Sx.Val.bool{True{}}), vt, U32.add(h0, 3), Nil{}, Test.end(nc), 3n+r),
      Equal.cong(Ln.Lane, Ln.Lane, x => With(x, True{}),
        Steps(9n, F.Fix.c(f), F.Lane.at(f, One.vals(vals, l, n, more), vt, l, Nil{}, Test.end(U32.inc(l)), Nat.add(12n, r))),
        F.Lane.at(f, Test.vals(Loop.vals(One.vals(vals, l, n, more), h0), nc, n, more), vt, U32.add(h0, 3), Nil{}, Test.end(nc), 3n+r),
        steps.nine(F.Fix.c(f),
          F.Lane.at(f, One.vals(vals, l, n, more), vt, l, Nil{}, Test.end(U32.inc(l)), 12n+r),
          F.Lane.at(f, One.vals(vals, l, n, more), vt, h0, Tt.Tail.code(Lo.Head(Sh.Exp.var{0}, F.Fix.ids(f), h0)), Tt.Tail.end(Lo.Head(Sh.Exp.var{0}, F.Fix.ids(f), h0)), 9n+r),
          F.Lane.at(f, Loop.vals(One.vals(vals, l, n, more), h0), vt, U32.add(h0, 3), Test.code(F.Fix.ids(f), nc), Test.end(nc), 6n+r),
          F.Lane.at(f, Test.vals(Loop.vals(One.vals(vals, l, n, more), h0), nc, n, more), vt, U32.add(h0, 3), Nil{}, Test.end(nc), 3n+r),
          steps.to.loop(f, One.vals(vals, l, n, more), vt, l, U32.inc(U32.inc(U32.inc(l))), U32.add(U32.inc(U32.inc(U32.inc(l))), 3), h0, F.Fix.ids(f), r,
            F.has.new(f, Test.vals(vals, U32.inc(l), n, more), U32.add(U32.inc(U32.inc(U32.inc(l))), 3), Sx.Val.bool{True{}}), b1, b2, b3),
          steps.loop.exit(f, One.vals(vals, l, n, more), vt, h0, F.Fix.ids(f), Test.tail(F.Fix.ids(f), nc), r, hv0, hs0, hz, ez4, b4),
          steps.test(f, Loop.vals(One.vals(vals, l, n, more), h0), vt, U32.add(h0, 3), nc, F.Fix.ids(f), n, more, 3n+r,
            keep.two(f, One.vals(vals, l, n, more), U32.add(h0, 4), Sp.Lit(0), U32.inc(U32.add(h0, 4)), Sx.Val.bool{False{}}, 12, Sp.Var(12, Tt.Ty.three()), hi, ei4, ei5),
            hn,
            keep.two(f, One.vals(vals, l, n, more), U32.add(h0, 4), Sp.Lit(0), U32.inc(U32.add(h0, 4)), Sx.Val.bool{False{}}, Sh.Ids.const(F.Fix.ids(f), 0), Sp.Lit(0), hz, ez4, ez5),
            ez6, ez7))),
      with.cond(f, Test.vals(Loop.vals(One.vals(vals, l, n, more), h0), nc, n, more), vt, U32.add(h0, 3), Nil{},
        U32.add(U32.inc(U32.inc(nc)), 3), U32.add(U32.inc(U32.inc(nc)), 1), U32.add(U32.inc(U32.inc(nc)), 2), 3n+r, True{})),
    quiet.last(f, Test.vals(Loop.vals(One.vals(vals, l, n, more), h0), nc, n, more), vt, U32.add(h0, 3), U32.inc(U32.inc(nc)), r, b5, b6))

def last.placed(+f: F.Fix, +ae: Sh.Code, +sb: Sh.Code, +ze: Sh.Code, +l: U32, +h0: U32, +nc: U32, +vals: F.Vals(), +vt: F.Vals(), +n: U32, +more: List<&2, Sx.Val>, +r: Nat,
  +pa: C.Placed(Tt.Code.blocks(Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ae, Sh.Code.end{}}, F.Fix.ids(f), U32.inc(l), 0, 0, Tt.Tail.goto(h0),
    Lo.Loop.blocks(Sh.Exp.var{0}, sb, F.Fix.ids(f), h0, Con{Tt.Tail.block(U32.add(h0, 3), Test.tail(F.Fix.ids(f), nc)),
      Tt.Code.blocks(Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ze, Sh.Code.end{}}, F.Fix.ids(f), nc, 0, 0, Tt.Tail.leave(), Nil{})})), f),
  +pa3: C.Placed(Con{Tt.Tail.block(U32.inc(U32.inc(U32.inc(l))), Tt.Tail.goto(h0)),
    Lo.Loop.blocks(Sh.Exp.var{0}, sb, F.Fix.ids(f), h0, Con{Tt.Tail.block(U32.add(h0, 3), Test.tail(F.Fix.ids(f), nc)),
      Tt.Code.blocks(Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ze, Sh.Code.end{}}, F.Fix.ids(f), nc, 0, 0, Tt.Tail.leave(), Nil{})})}, f),
  +pr4: C.Placed(Con{Tt.Tail.block(U32.add(h0, 3), Test.tail(F.Fix.ids(f), nc)),
    Tt.Code.blocks(Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ze, Sh.Code.end{}}, F.Fix.ids(f), nc, 0, 0, Tt.Tail.leave(), Nil{})}, f),
  +hv0: F.Has(f, One.vals(vals, l, n, more), Sh.Ids.var(F.Fix.ids(f), 0), Sp.Var(Ck.First(), Tt.Ty.word())),
  +hs0: {Tr.Tree.get(Sx.Val, vt, Ck.First()) == Some{Sp.Lit(0)} : Maybe<&2, Sx.Val>},
  +hz: F.Has(f, One.vals(vals, l, n, more), Sh.Ids.const(F.Fix.ids(f), 0), Sp.Lit(0)),
  +hi: F.Has(f, One.vals(vals, l, n, more), 12, Sp.Var(12, Tt.Ty.three())),
  +hn: {Tr.Tree.get(Sx.Val, vt, 12) == Some{St.Number(n, more)} : Maybe<&2, Sx.Val>},
  +ez4: {U32.is_eq(Sh.Ids.const(F.Fix.ids(f), 0), U32.add(h0, 4)) == False{} : Bool},
  +ez5: {U32.is_eq(Sh.Ids.const(F.Fix.ids(f), 0), U32.inc(U32.add(h0, 4))) == False{} : Bool},
  +ez6: {U32.is_eq(Sh.Ids.const(F.Fix.ids(f), 0), nc) == False{} : Bool},
  +ez7: {U32.is_eq(Sh.Ids.const(F.Fix.ids(f), 0), U32.inc(nc)) == False{} : Bool},
  +ei4: {U32.is_eq(12, U32.add(h0, 4)) == False{} : Bool},
  +ei5: {U32.is_eq(12, U32.inc(U32.add(h0, 4))) == False{} : Bool}) ->
  Od.Quiet(3n, F.Fix.c(f), With(Steps(9n, F.Fix.c(f), F.Lane.at(f, One.vals(vals, l, n, more), vt, l, Nil{}, Test.end(U32.inc(l)), Nat.add(12n, r))), True{})):
  last.with(f, vals, vt, l, h0, nc, n, more, r, hv0, hs0, hz, hi, hn, ez4, ez5, ez6, ez7, ei4, ei5,
    placed.if.yes(f, ae, U32.inc(l), Tt.Tail.goto(h0),
      Lo.Loop.blocks(Sh.Exp.var{0}, sb, F.Fix.ids(f), h0, Con{Tt.Tail.block(U32.add(h0, 3), Test.tail(F.Fix.ids(f), nc)),
        Tt.Code.blocks(Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ze, Sh.Code.end{}}, F.Fix.ids(f), nc, 0, 0, Tt.Tail.leave(), Nil{})}), pa),
    C.placed.head(f, U32.inc(U32.inc(U32.inc(l))), Tt.Tail.goto(h0),
      Lo.Loop.blocks(Sh.Exp.var{0}, sb, F.Fix.ids(f), h0, Con{Tt.Tail.block(U32.add(h0, 3), Test.tail(F.Fix.ids(f), nc)),
        Tt.Code.blocks(Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ze, Sh.Code.end{}}, F.Fix.ids(f), nc, 0, 0, Tt.Tail.leave(), Nil{})}), pa3),
    placed.loop.head(f, sb, h0,
      Con{Tt.Tail.block(U32.add(h0, 3), Test.tail(F.Fix.ids(f), nc)),
        Tt.Code.blocks(Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ze, Sh.Code.end{}}, F.Fix.ids(f), nc, 0, 0, Tt.Tail.leave(), Nil{})},
      C.placed.next(f, Tt.Tail.block(U32.inc(U32.inc(U32.inc(l))), Tt.Tail.goto(h0)),
        Lo.Loop.blocks(Sh.Exp.var{0}, sb, F.Fix.ids(f), h0, Con{Tt.Tail.block(U32.add(h0, 3), Test.tail(F.Fix.ids(f), nc)),
          Tt.Code.blocks(Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ze, Sh.Code.end{}}, F.Fix.ids(f), nc, 0, 0, Tt.Tail.leave(), Nil{})}), pa3)),
    C.placed.head(f, U32.add(h0, 3), Test.tail(F.Fix.ids(f), nc),
      Tt.Code.blocks(Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ze, Sh.Code.end{}}, F.Fix.ids(f), nc, 0, 0, Tt.Tail.leave(), Nil{}), pr4),
    placed.if.yes(f, ze, nc, Tt.Tail.leave(), Nil{},
      C.placed.next(f, Tt.Tail.block(U32.add(h0, 3), Test.tail(F.Fix.ids(f), nc)),
        Tt.Code.blocks(Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ze, Sh.Code.end{}}, F.Fix.ids(f), nc, 0, 0, Tt.Tail.leave(), Nil{}), pr4)),
    C.placed.head(f, U32.inc(U32.inc(nc)), Tt.Tail.leave(), Nil{},
      placed.if.after(f, ze, nc, Tt.Tail.leave(), Nil{},
        C.placed.next(f, Tt.Tail.block(U32.add(h0, 3), Test.tail(F.Fix.ids(f), nc)),
          Tt.Code.blocks(Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ze, Sh.Code.end{}}, F.Fix.ids(f), nc, 0, 0, Tt.Tail.leave(), Nil{}), pr4))))

def last.split(+f: F.Fix, +ae: Sh.Code, +sb: Sh.Code, +ze: Sh.Code, +l: U32, +h0: U32, +nc: U32, +vals: F.Vals(), +vt: F.Vals(), +n: U32, +more: List<&2, Sx.Val>, +r: Nat,
  +pa: C.Placed(Tt.Code.blocks(Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ae, Sh.Code.end{}}, F.Fix.ids(f), U32.inc(l), 0, 0, Tt.Tail.goto(h0),
    Lo.Loop.blocks(Sh.Exp.var{0}, sb, F.Fix.ids(f), h0, Con{Tt.Tail.block(U32.add(h0, 3), Test.tail(F.Fix.ids(f), nc)),
      Tt.Code.blocks(Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ze, Sh.Code.end{}}, F.Fix.ids(f), nc, 0, 0, Tt.Tail.leave(), Nil{})})), f),
  +pa3: C.Placed(Con{Tt.Tail.block(U32.inc(U32.inc(U32.inc(l))), Tt.Tail.goto(h0)),
    Lo.Loop.blocks(Sh.Exp.var{0}, sb, F.Fix.ids(f), h0, Con{Tt.Tail.block(U32.add(h0, 3), Test.tail(F.Fix.ids(f), nc)),
      Tt.Code.blocks(Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ze, Sh.Code.end{}}, F.Fix.ids(f), nc, 0, 0, Tt.Tail.leave(), Nil{})})}, f),
  +hv0: F.Has(f, One.vals(vals, l, n, more), Sh.Ids.var(F.Fix.ids(f), 0), Sp.Var(Ck.First(), Tt.Ty.word())),
  +hs0: {Tr.Tree.get(Sx.Val, vt, Ck.First()) == Some{Sp.Lit(0)} : Maybe<&2, Sx.Val>},
  +hz: F.Has(f, One.vals(vals, l, n, more), Sh.Ids.const(F.Fix.ids(f), 0), Sp.Lit(0)),
  +hi: F.Has(f, One.vals(vals, l, n, more), 12, Sp.Var(12, Tt.Ty.three())),
  +hn: {Tr.Tree.get(Sx.Val, vt, 12) == Some{St.Number(n, more)} : Maybe<&2, Sx.Val>},
  +ez4: {U32.is_eq(Sh.Ids.const(F.Fix.ids(f), 0), U32.add(h0, 4)) == False{} : Bool},
  +ez5: {U32.is_eq(Sh.Ids.const(F.Fix.ids(f), 0), U32.inc(U32.add(h0, 4))) == False{} : Bool},
  +ez6: {U32.is_eq(Sh.Ids.const(F.Fix.ids(f), 0), nc) == False{} : Bool},
  +ez7: {U32.is_eq(Sh.Ids.const(F.Fix.ids(f), 0), U32.inc(nc)) == False{} : Bool},
  +ei4: {U32.is_eq(12, U32.add(h0, 4)) == False{} : Bool},
  +ei5: {U32.is_eq(12, U32.inc(U32.add(h0, 4))) == False{} : Bool}) ->
  Od.Quiet(3n, F.Fix.c(f), With(Steps(9n, F.Fix.c(f), F.Lane.at(f, One.vals(vals, l, n, more), vt, l, Nil{}, Test.end(U32.inc(l)), Nat.add(12n, r))), True{})):
  last.placed(f, ae, sb, ze, l, h0, nc, vals, vt, n, more, r, pa, pa3,
    placed.loop.after(f, sb, h0,
      Con{Tt.Tail.block(U32.add(h0, 3), Test.tail(F.Fix.ids(f), nc)),
        Tt.Code.blocks(Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ze, Sh.Code.end{}}, F.Fix.ids(f), nc, 0, 0, Tt.Tail.leave(), Nil{})},
      C.placed.next(f, Tt.Tail.block(U32.inc(U32.inc(U32.inc(l))), Tt.Tail.goto(h0)),
        Lo.Loop.blocks(Sh.Exp.var{0}, sb, F.Fix.ids(f), h0, Con{Tt.Tail.block(U32.add(h0, 3), Test.tail(F.Fix.ids(f), nc)),
          Tt.Code.blocks(Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ze, Sh.Code.end{}}, F.Fix.ids(f), nc, 0, 0, Tt.Tail.leave(), Nil{})}), pa3)),
    hv0, hs0, hz, hi, hn, ez4, ez5, ez6, ez7, ei4, ei5)

def last.from(+f: F.Fix, +ae: Sh.Code, +sb: Sh.Code, +ze: Sh.Code, +l: U32, +vals: F.Vals(), +vt: F.Vals(), +n: U32, +more: List<&2, Sx.Val>, +r: Nat,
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
  Od.Quiet(3n, F.Fix.c(f), With(Steps(9n, F.Fix.c(f), F.Lane.at(f, One.vals(vals, l, n, more), vt, l, Nil{}, Test.end(U32.inc(l)), Nat.add(12n, r))), True{})):
  last.split(f, ae, sb, ze, l,
    Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4)),
    Tt.Code.next(sb, U32.inc(U32.inc(U32.add(Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4)), 4)))),
    vals, vt, n, more, r, pl,
    placed.if.after(f, ae, U32.inc(l), Tt.Tail.goto(Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4))),
      Lo.Loop.blocks(Sh.Exp.var{0}, sb, F.Fix.ids(f), Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4)),
        Con{Tt.Tail.block(U32.add(Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4)), 3),
          Test.tail(F.Fix.ids(f), Tt.Code.next(sb, U32.inc(U32.inc(U32.add(Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4)), 4)))))),
          Tt.Code.blocks(Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ze, Sh.Code.end{}}, F.Fix.ids(f),
            Tt.Code.next(sb, U32.inc(U32.inc(U32.add(Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4)), 4)))), 0, 0, Tt.Tail.leave(), Nil{})}), pl),
    keep.one(f, vals, l, n, more, Sh.Ids.var(F.Fix.ids(f), 0), Sp.Var(Ck.First(), Tt.Ty.word()), hv0, ev1, ev2, ev3),
    hs0,
    keep.one(f, vals, l, n, more, Sh.Ids.const(F.Fix.ids(f), 0), Sp.Lit(0), hz, ez1, ez2, ez3),
    keep.one(f, vals, l, n, more, 12, Sp.Var(12, Tt.Ty.three()), hi, ei1, ei2, ei3),
    hn, ez4, ez5, ez6, ez7, ei4, ei5)

def h0.is() -> {Tt.Code.next(If.no(Ck.A(Ma.Machine.shader())), U32.add(U32.inc(U32.inc(U32.inc(Ck.Label()))), 4)) == 155 : U32}:
  Equal.trans(U32,
    Tt.Code.next(If.no(Ck.A(Ma.Machine.shader())), U32.add(U32.inc(U32.inc(U32.inc(Ck.Label()))), 4)),
    Tt.Code.next(Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, If.no(Ck.A(Ma.Machine.shader())), Sh.Code.end{}}, U32.inc(Ck.Label())), 155,
    Equal.sym(U32,
      Tt.Code.next(Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, If.no(Ck.A(Ma.Machine.shader())), Sh.Code.end{}}, U32.inc(Ck.Label())),
      Tt.Code.next(If.no(Ck.A(Ma.Machine.shader())), U32.add(U32.inc(U32.inc(U32.inc(Ck.Label()))), 4)),
      next.if(If.no(Ck.A(Ma.Machine.shader())), Ck.Label())),
    Equal.trans(U32,
      Tt.Code.next(Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, If.no(Ck.A(Ma.Machine.shader())), Sh.Code.end{}}, U32.inc(Ck.Label())),
      Tt.Code.next(Ck.A(Ma.Machine.shader()), U32.inc(Ck.Label())), 155,
      Equal.cong(Sh.Code, U32, x => Tt.Code.next(x, U32.inc(Ck.Label())),
        Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, If.no(Ck.A(Ma.Machine.shader())), Sh.Code.end{}}, Ck.A(Ma.Machine.shader()),
        Equal.sym(Sh.Code, Ck.A(Ma.Machine.shader()), Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, If.no(Ck.A(Ma.Machine.shader())), Sh.Code.end{}}, a.is())),
      u32.map(x => Tt.Code.next(Ck.A(Ma.Machine.shader()), x), U32.inc(Ck.Label()), 121, 155,
        u32.map(x => U32.inc(x), Ck.Label(), 120, 121, Ck.label.is(), {==}), h0.num())))

def nc.is() -> {Tt.Code.next(Ck.B(Ma.Machine.shader()), U32.inc(U32.inc(U32.add(Tt.Code.next(If.no(Ck.A(Ma.Machine.shader())), U32.add(U32.inc(U32.inc(U32.inc(Ck.Label()))), 4)), 4)))) == 2706 : U32}:
  u32.map(x => Tt.Code.next(Ck.B(Ma.Machine.shader()), x),
    U32.inc(U32.inc(U32.add(Tt.Code.next(If.no(Ck.A(Ma.Machine.shader())), U32.add(U32.inc(U32.inc(U32.inc(Ck.Label()))), 4)), 4))), 161, 2706,
    u32.map(x => U32.inc(U32.inc(U32.add(x, 4))), Tt.Code.next(If.no(Ck.A(Ma.Machine.shader())), U32.add(U32.inc(U32.inc(U32.inc(Ck.Label()))), 4)), 155, 161, h0.is(), {==}), nc.num())

def fix.var0(+n: U32, +more: List<&2, Sx.Val>) -> {Sh.Ids.var(F.Fix.ids(Ck.Fix(n, n, more, Bare())), 0) == 92 : U32}:
  Equal.trans(U32, Sh.Ids.var(F.Fix.ids(Ck.Fix(n, n, more, Bare())), 0), Sh.Ids.var(Ck.Ids(), 0), 92,
    Equal.cong(Sh.Ids, U32, x => Sh.Ids.var(x, 0), F.Fix.ids(Ck.Fix(n, n, more, Bare())), Ck.Ids(), fix.ids(n, more)),
    Equal.trans(U32, Sh.Ids.var(Ck.Ids(), 0), St.Var0(), 92, var0.eq(Unit{}), var0.is()))

def fix.const0(+n: U32, +more: List<&2, Sx.Val>) -> {Sh.Ids.const(F.Fix.ids(Ck.Fix(n, n, more, Bare())), 0) == 18 : U32}:
  Equal.trans(U32, Sh.Ids.const(F.Fix.ids(Ck.Fix(n, n, more, Bare())), 0), Sh.Ids.const(Ck.Ids(), 0), 18,
    Equal.cong(Sh.Ids, U32, x => Sh.Ids.const(x, 0), F.Fix.ids(Ck.Fix(n, n, more, Bare())), Ck.Ids(), fix.ids(n, more)),
    const.zero.is(Unit{}))

def last.run.go(+f: F.Fix, +sa: Sh.Code, +st: Sh.Exp, +sb: Sh.Code, +sc: Sh.Code, +ae: Sh.Code, +ze: Sh.Code, +l: U32, +vals: F.Vals(), +vt: F.Vals(), +n: U32, +more: List<&2, Sx.Val>, +r: Nat,
  +ea: {sa == Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ae, Sh.Code.end{}} : Sh.Code},
  +et: {st == Sh.Exp.var{0} : Sh.Exp},
  +ec: {sc == Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ze, Sh.Code.end{}} : Sh.Code},
  +pl: C.Placed(S.Shader.rest(sa, st, sb, sc, F.Fix.ids(f), l), f),
  +hv0: F.Has(f, vals, Sh.Ids.var(F.Fix.ids(f), 0), Sp.Var(Ck.First(), Tt.Ty.word())),
  +hs0: {Tr.Tree.get(Sx.Val, vt, Ck.First()) == Some{Sp.Lit(0)} : Maybe<&2, Sx.Val>},
  +hz: F.Has(f, vals, Sh.Ids.const(F.Fix.ids(f), 0), Sp.Lit(0)),
  +hi: F.Has(f, vals, 12, Sp.Var(12, Tt.Ty.three())),
  +hn: {Tr.Tree.get(Sx.Val, vt, 12) == Some{St.Number(n, more)} : Maybe<&2, Sx.Val>},
  +el1: {U32.inc(l) == 121 : U32},
  +el2: {U32.inc(U32.inc(l)) == 122 : U32},
  +elc: {U32.add(U32.inc(U32.inc(U32.inc(l))), 3) == 126 : U32},
  +ehl: {U32.add(Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4)), 4) == 159 : U32},
  +ehy: {U32.inc(U32.add(Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4)), 4)) == 160 : U32},
  +enc: {Tt.Code.next(sb, U32.inc(U32.inc(U32.add(Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4)), 4)))) == 2706 : U32},
  +en1: {U32.inc(Tt.Code.next(sb, U32.inc(U32.inc(U32.add(Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4)), 4))))) == 2707 : U32},
  +ev0: {Sh.Ids.var(F.Fix.ids(f), 0) == 92 : U32},
  +ez0: {Sh.Ids.const(F.Fix.ids(f), 0) == 18 : U32}) ->
  Od.Quiet(3n, F.Fix.c(f), With(Steps(9n, F.Fix.c(f), F.Lane.at(f, One.vals(vals, l, n, more), vt, l, Nil{}, Test.end(U32.inc(l)), Nat.add(12n, r))), True{})):
  last.from(f, ae, sb, ze, l, vals, vt, n, more, r,
    placed.rw(sa, Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ae, Sh.Code.end{}}, st, Sh.Exp.var{0}, sb, sc, Sh.Code.if{Sh.Exp.lane{}, Sh.Code.end{}, ze, Sh.Code.end{}}, f, l, ea, et, ec, pl),
    hv0, hs0, hz, hi, hn,
    neq.u32(Sh.Ids.var(F.Fix.ids(f), 0), 92, U32.inc(l), 121, ev0, el1, {==}),
    neq.u32(Sh.Ids.var(F.Fix.ids(f), 0), 92, U32.inc(U32.inc(l)), 122, ev0, el2, {==}),
    neq.u32(Sh.Ids.var(F.Fix.ids(f), 0), 92, U32.add(U32.inc(U32.inc(U32.inc(l))), 3), 126, ev0, elc, {==}),
    neq.u32(Sh.Ids.const(F.Fix.ids(f), 0), 18, U32.inc(l), 121, ez0, el1, {==}),
    neq.u32(Sh.Ids.const(F.Fix.ids(f), 0), 18, U32.inc(U32.inc(l)), 122, ez0, el2, {==}),
    neq.u32(Sh.Ids.const(F.Fix.ids(f), 0), 18, U32.add(U32.inc(U32.inc(U32.inc(l))), 3), 126, ez0, elc, {==}),
    neq.u32(Sh.Ids.const(F.Fix.ids(f), 0), 18, U32.add(Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4)), 4), 159, ez0, ehl, {==}),
    neq.u32(Sh.Ids.const(F.Fix.ids(f), 0), 18, U32.inc(U32.add(Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4)), 4)), 160, ez0, ehy, {==}),
    neq.u32(Sh.Ids.const(F.Fix.ids(f), 0), 18, Tt.Code.next(sb, U32.inc(U32.inc(U32.add(Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4)), 4)))), 2706, ez0, enc, {==}),
    neq.u32(Sh.Ids.const(F.Fix.ids(f), 0), 18, U32.inc(Tt.Code.next(sb, U32.inc(U32.inc(U32.add(Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4)), 4))))), 2707, ez0, en1, {==}),
    neq.u32(12, 12, U32.inc(l), 121, {==}, el1, {==}),
    neq.u32(12, 12, U32.inc(U32.inc(l)), 122, {==}, el2, {==}),
    neq.u32(12, 12, U32.add(U32.inc(U32.inc(U32.inc(l))), 3), 126, {==}, elc, {==}),
    neq.u32(12, 12, U32.add(Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4)), 4), 159, {==}, ehl, {==}),
    neq.u32(12, 12, U32.inc(U32.add(Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4)), 4)), 160, {==}, ehy, {==}))

def last.run(+f: F.Fix, +sa: Sh.Code, +st: Sh.Exp, +sb: Sh.Code, +sc: Sh.Code, +ae: Sh.Code, +ze: Sh.Code, +l: U32, +vals: F.Vals(), +vt: F.Vals(), +n: U32, +more: List<&2, Sx.Val>, +r: Nat,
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
  Od.Quiet(3n, F.Fix.c(f), With(Steps(9n, F.Fix.c(f), F.Lane.at(f, One.vals(vals, l, n, more), vt, l, Nil{}, Test.end(U32.inc(l)), Nat.add(12n, r))), True{})):
  last.run.go(f, sa, st, sb, sc, ae, ze, l, vals, vt, n, more, r, ea, et, ec, pl, hv0, hs0, hz, hi, hn,
    u32.map(x => U32.inc(x), l, 120, 121, el, {==}),
    u32.map(x => U32.inc(U32.inc(x)), l, 120, 122, el, {==}),
    u32.map(x => U32.add(U32.inc(U32.inc(U32.inc(x))), 3), l, 120, 126, el, {==}),
    u32.map(x => U32.add(x, 4), Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4)), 155, 159, eh0, {==}),
    u32.map(x => U32.inc(U32.add(x, 4)), Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4)), 155, 160, eh0, {==}),
    enc,
    u32.map(x => U32.inc(x), Tt.Code.next(sb, U32.inc(U32.inc(U32.add(Tt.Code.next(ae, U32.add(U32.inc(U32.inc(U32.inc(l))), 4)), 4)))), 2706, 2707, enc, {==}),
    ev0, ez0)

def two.open(+n: U32, +more: List<&2, Sx.Val>, +r: Nat, +b: Bool) ->
  {Two(n, more, r, b) == With(Steps(9n, Ck.Code(), One(n, more, r, True{})), b) : Ln.Lane}:
  {==}

def last.at(+c1: Ln.Code, +c2: Ln.Code, +l: Ln.Lane, ec: {c1 == c2 : Ln.Code}, q: Od.Quiet(3n, c1, With(Steps(9n, c1, l), True{}))) ->
  Od.Quiet(3n, c2, With(Steps(9n, c2, l), True{})):
  %ec : Od.Quiet(3n, _, With(Steps(9n, _, l), True{}))
  q

def cong.two(+c: Ln.Code, +l1: Ln.Lane, +l2: Ln.Lane, +b: Bool, e: {l1 == l2 : Ln.Lane}) ->
  {With(Steps(9n, c, l1), b) == With(Steps(9n, c, l2), b) : Ln.Lane}:
  Equal.cong(Ln.Lane, Ln.Lane, x => With(Steps(9n, c, x), b), l1, l2, e)

def last.true(+n: U32, +more: List<&2, Sx.Val>, +r: Nat) -> Od.Quiet(3n, Ck.Code(), Two(n, more, r, True{})):
  quiet.lane(3n, Ck.Code(), Two(n, more, r, True{}),
    With(Steps(9n, Ck.Code(), F.Lane.at(Ck.Fix(n, n, more, Bare()), One.vals(St.Vals(), Ck.Label(), n, more), St.Clear(n, more), Ck.Label(), Nil{}, Test.end(U32.inc(Ck.Label())), Nat.add(12n, r))), True{}),
    Equal.trans(Ln.Lane, Two(n, more, r, True{}), With(Steps(9n, Ck.Code(), One(n, more, r, True{})), True{}),
      With(Steps(9n, Ck.Code(), F.Lane.at(Ck.Fix(n, n, more, Bare()), One.vals(St.Vals(), Ck.Label(), n, more), St.Clear(n, more), Ck.Label(), Nil{}, Test.end(U32.inc(Ck.Label())), Nat.add(12n, r))), True{}),
      two.open(n, more, r, True{}),
      cong.two(Ck.Code(), One(n, more, r, True{}),
        F.Lane.at(Ck.Fix(n, n, more, Bare()), One.vals(St.Vals(), Ck.Label(), n, more), St.Clear(n, more), Ck.Label(), Nil{}, Test.end(U32.inc(Ck.Label())), Nat.add(12n, r)),
        True{}, one.eq(n, more, r))),
    last.at(F.Fix.c(Ck.Fix(n, n, more, Bare())), Ck.Code(),
      F.Lane.at(Ck.Fix(n, n, more, Bare()), One.vals(St.Vals(), Ck.Label(), n, more), St.Clear(n, more), Ck.Label(), Nil{}, Test.end(U32.inc(Ck.Label())), Nat.add(12n, r)),
      St.fix.c(n, n, more, Bare()),
      last.run(Ck.Fix(n, n, more, Bare()), Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()),
        If.no(Ck.A(Ma.Machine.shader())), If.no(Ck.Z(Ma.Machine.shader())), Ck.Label(), St.Vals(), St.Clear(n, more), n, more, r,
        a.is(), t.is(), z.is(), Tn.placed(n, n, more, Bare()),
        var0.of(Ck.Fix(n, n, more, Bare()), St.Vals(), S.Made.ss(28n, Ck.First()), Ck.First(), S.Made.ss(27n, U32.inc(Ck.First())), ss.open(), St.vars(n, n, more, Bare())),
        slot0.of(S.Made.ss(28n, Ck.First()), Ck.First(), S.Made.ss(27n, U32.inc(Ck.First())), S.Zeros(28n), 0, S.Zeros(27n), St.Clear(n, more), ss.open(), zeros.open(), St.slots(n, more)),
        has.const(Ck.Fix(n, n, more, Bare()), St.Vals(), F.Fix.ids(Ck.Fix(n, n, more, Bare())), Ck.Ids(), Sp.Lit(0), fix.ids(n, more), St.zero(n, n, more, Bare())),
        input.has(Ck.Fix(n, n, more, Bare()), St.Vals(), St.input(n, n, more, Bare())),
        St.number(n, more), Ck.label.is(), h0.is(), nc.is(), fix.var0(n, more), fix.const0(n, more))))

def last(b: Bool, +n: U32, +more: List<&2, Sx.Val>, +r: Nat, e: Yes(b)) -> Od.Quiet(3n, Ck.Code(), Two(n, more, r, b)):
  match b:
    case False{}:
      K.ff(Od.Quiet(3n, Ck.Code(), Two(n, more, r, False{})), e)
    case True{}:
      last.true(n, more, r)
