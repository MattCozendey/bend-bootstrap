import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../../Spirv/shared/value.bend as Vl
import ../../../../Spirv/shared/lane.bend as Ln
import ../../../../Spirv/shared/dispatch.bend as Ds
import ../../../../Spirv/shared/proofs/order.bend as Od
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/tree.bend as Tt
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/steps.bend as Sp
import ../../Shader/proofs/shader.bend as S
import ../impl.bend as Ma
import ./checks.bend as Ck
import ./start.bend as St
import ./asks.bend as As
import ./others.bend as Ot
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/double.bend as Dou
import ../../Shader/proofs/facts.bend as Fac

# A dispatch of the machine
# =========================


def Fits(+n: Nat) -> Data:
  K.Yes(N.fits(32n, n))

# Numbers
# -------

def by.one(+n: Nat) -> K.P2({Nat.div(n, 1n) == n : Nat}, {Nat.mod(n, 1n) == 0n : Nat}):
  Dv.divmod.of(n, n, 0n, 0n, (Equal.sym(Nat, Nat.add(Nat.mul(n, 1n), 0n), n, (%Li.mul.one(n) : {Nat.add(Nat.mul(n, 1n), 0n) == _ : Nat}; K.add.zero(Nat.mul(n, 1n)))), {==}))

def div.nat(+a: Nat, +b: Nat, +q: Nat, ha: Fits(a), hb: Fits(b), e: {Nat.div(a, b) == q : Nat}) -> {U32.div(U.U(a), U.U(b)) == U.U(q) : U32}:
  %e : {U32.div(U.U(a), U.U(b)) == U.U(_) : U32}
  Dv.u32.div(a, b, ha, hb)

def mod.nat(+a: Nat, +b: Nat, +q: Nat, ha: Fits(a), hb: Fits(b), e: {Nat.mod(a, b) == q : Nat}) -> {U32.mod(U.U(a), U.U(b)) == U.U(q) : U32}:
  %e : {U32.mod(U.U(a), U.U(b)) == U.U(_) : U32}
  Dv.u32.mod(a, b, ha, hb)

def times.one(+n: Nat, +h: Fits(n)) -> {U32.mul(U.U(n), 1) == U.U(n) : U32}:
  -t1 = Word.mul(32n, N.from(32n, n), N.from(32n, 1n))
  %Equal.sym(U32, U.U(n), U32{N.from(32n, n)}, N.u32.from(n)) : {U32.mul(_, 1) == _ : U32}
  %Li.mul.one(n) : {U32{t1} == U32{N.from(32n, _)} : U32}
  %U.mul(32n, n, 1n, h) : {U32{t1} == U32{_} : U32}
  {==}

def fits.less(+n: Nat, +g: Nat, +h: L.Le(1n+n, g), +f: Fits(g)) -> Fits(n):
  N.fits.le(32n, n, g, K.trans.succ(n, g, h), f)

# The number of the lane, as the shader reads it
# ----------------------------------------------

def One() -> Sx.Three:
  Sx.Three{1, 1, 1}

def Groups(g: U32) -> Sx.Three:
  Sx.Three{g, 1, 1}

# y and z
def Zeros() -> List<&2, Sx.Val>:
  [Sp.Lit(0), Sp.Lit(0)]

# d and o: the number of the group, and that of the lane in it
def Seen(+d: U32, +o: U32, +g: U32) -> Sx.Three:
  Ds.Three.spot(Ds.Three.place(d, Groups(g)), One(), Ds.Three.place(o, One()))

# LAW: the shader sees the number of the lane, of g ones
def number(+n: Nat, +g: U32, +h: L.Le(1n+n, U32.to_nat(g))) ->
  {Ds.Which.input(Ds.Which.of(U.U(n), Groups(g), One()), 28) == Some{St.Number(U.U(n), Zeros())} : Maybe<&2, Sx.Val>}:
  -t3 = U32.div(U.U(n), 1)
  -t2 = U32.mod(U.U(n), 1)
  -t1: Sx.Three = Sx.Three{U.U(n), 0, 0}
  %Equal.cong(Sx.Val, Maybe<&2, Sx.Val>, x => Some{x}, Sx.Val.parts{[Vl.U32.val(U.U(n)), Vl.U32.val(0), Vl.U32.val(0)]}, St.Number(U.U(n), Zeros()), {\{U32: _ => {==}; \{}} : @x2: U32 -> {Sx.Val.parts{[Vl.U32.val(x2), Vl.U32.val(0), Vl.U32.val(0)]} == St.Number(x2, Zeros()) : Sx.Val}}(U.U(n))) : {Some{Ds.Three.val(Seen(t3, t2, g))} == _ : Maybe<&2, Sx.Val>}
  Equal.cong(Sx.Three, Maybe<&2, Sx.Val>, x => Some{Ds.Three.val(x)}, Seen(t3, t2, g), t1, (%U321.back(g) : {Seen(t3, t2, _) == t1 : Sx.Three}; By.nat(U32.to_nat(g), g2 => @h2: L.Le(1n+n, g2) -> @f: Fits(g2) -> {Seen(t3, t2, U.U(g2)) == t1 : Sx.Three}, h2 => f => K.ff({Seen(t3, t2, 0) == t1 : Sx.Three}, h2), +c => +h2 => +f => (-t4 = U32.add(U32.mul(U32.mod(U.U(n), U.U(1n+c)), 1), 0); (+g3 = fits.less(n, 1n+c, h2, f); %Equal.sym(U32, t3, U.U(n), div.nat(n, 1n, n, g3, {==}, K.p2.fst({Nat.div(n, 1n) == n : Nat}, {Nat.mod(n, 1n) == 0n : Nat}, by.one(n)))) : {Seen(_, t2, U.U(1n+c)) == t1 : Sx.Three}; %Equal.sym(U32, t2, 0, mod.nat(n, 1n, 0n, g3, {==}, K.p2.snd({Nat.div(n, 1n) == n : Nat}, {Nat.mod(n, 1n) == 0n : Nat}, by.one(n)))) : {Seen(U.U(n), _, U.U(1n+c)) == t1 : Sx.Three}; (%Equal.sym(U32, U32.mul(U.U(1n+c), 1), U.U(1n+c), times.one(1n+c, f)) : {Sx.Three{t4, U32.add(U32.mul(U32.mod(U32.div(U.U(n), U.U(1n+c)), 1), 1), 0), U32.add(U32.mul(U32.div(U.U(n), _), 1), 0)} == t1 : Sx.Three}; %Equal.sym(U32, U32.div(U.U(n), U.U(1n+c)), 0, div.nat(n, 1n+c, 0n, g3, f, K.p2.fst({Nat.div(n, 1n+c) == 0n : Nat}, {Nat.mod(n, 1n+c) == n : Nat}, Dv.over(n, c, h2)))) : {Sx.Three{t4, U32.add(U32.mul(U32.mod(_, 1), 1), 0), U32.add(U32.mul(_, 1), 0)} == t1 : Sx.Three}; %Equal.sym(U32, U32.mod(U.U(n), U.U(1n+c)), U.U(n), mod.nat(n, 1n+c, n, g3, f, K.p2.snd({Nat.div(n, 1n+c) == 0n : Nat}, {Nat.mod(n, 1n+c) == n : Nat}, Dv.over(n, c, h2)))) : {Sx.Three{U32.add(U32.mul(_, 1), 0), 0, 0} == t1 : Sx.Three}; %Equal.sym(U32, U32.mul(U.U(n), 1), U.U(n), times.one(n, g3)) : {Sx.Three{U32.add(_, 0), 0, 0} == t1 : Sx.Three}; (%K.add.zero(n) : {Sx.Three{U32.add(U.U(n), 0), 0, 0} == Sx.Three{U.U(_), 0, 0} : Sx.Three}; %U.add(n, 0n) : {Sx.Three{U32.add(U.U(n), 0), 0, 0} == Sx.Three{_, 0, 0} : Sx.Three}; {==})))))(h)(Dou.fits.u32(g))))

# The lanes before their first step
# ---------------------------------

def Started.with(v: Maybe<&2, Sx.Val>, +c: Ln.Code, +n: U32, +turns: Nat) -> Maybe<&2, Ln.Lane>:
  match v:
    case None{}:
      v
    case Some{x}:
      Maybe.bind(&2, Sx.Fun, Ln.Lane, Ln.Code.fun(c, 13),
        g => Maybe.map(&2, Ln.Lane, Ln.Lane, l => Ln.Lane.root(l), Ln.Lane.call(g, Nil{}, Ds.Lane.new(n, Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, x), turns), 0)))

# what a lane has when its input is v
def Started(v: Maybe<&2, Sx.Val>, +n: U32, +turns: Nat) -> Maybe<&2, Ln.Lane>:
  Started.with(v, Ck.Code(), n, turns)

def Begin.lane(+n: U32, +more: List<&2, Sx.Val>, +turns: Nat, +lbl: U32, +tail: Tt.Tail) -> Ln.Lane:
  Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{St.Input(n, more), Ck.First()}, Nil{}, lbl, Tt.Tail.code(tail), Tt.Tail.end(tail), None{}, turns}

def Begin.from(+n: U32, +more: List<&2, Sx.Val>, +turns: Nat, +vars: U32, +a: Sh.Code, +ids: Sh.Ids, +lbl: U32) -> Ln.Lane:
  Begin.lane(n, more, turns, lbl, Tt.Tail.start(vars, ids, S.Shader.first(a, ids, lbl)))


def begin.main(+s: Sh.Shader, +n: U32, +more: List<&2, Sx.Val>, +turns: Nat) ->
  {Maybe.map(&2, Ln.Lane, Ln.Lane, l => Ln.Lane.root(l),
    Ln.Lane.call(Tt.Shader.main(s), Nil{}, Ds.Lane.new(n, St.set.none(n, more), turns), 0))
    == Some{Begin.from(n, more, turns, Tt.Shader.vars(s), Ck.A(s), Tt.Shader.ids(s), Sh.Ids.var(Tt.Shader.ids(s), Tt.Shader.vars(s)))} : Maybe<&2, Ln.Lane>}:
  match s:
    case Sh.Shader{+vars, +a, +t, +b, +c}:
      +t2 = Tt.Shader.ids(s)
      +t1 = Sh.Ids.var(t2, vars)
      {\{Tt.Tail: _ => _ => _ => {==}; \{}} : @tail2: Tt.Tail -> {Maybe.map(&2, Ln.Lane, Ln.Lane, l3 => Ln.Lane.root(l3), Ln.Lane.call(Sx.Fun{13, Tt.Ty.main(), Nil{}, Con{Tt.Tail.block(t1, tail2), S.Shader.rest(a, t, b, c, t2, t1)}}, Nil{}, Ds.Lane.new(n, St.set.none(n, more), turns), 0)) == Some{Begin.lane(n, more, turns, t1, tail2)} : Maybe<&2, Ln.Lane>}}(Tt.Tail.start(vars, t2, S.Shader.first(a, t2, t1)))

def begin.vars(-u: Unit) -> {Tt.vars.shader() == Ma.Vars.count() : U32}:
  {==}

# the module's number of words is not in its code
def code(+words: Nat) -> {Ds.Code.of(Ck.Tree(words)) == Ck.Code() : Ln.Code}:
  {==}

def start(+words: Nat, +n: Nat, +g: U32, +turns: Nat, +h: L.Le(1n+n, U32.to_nat(g))) ->
  {Ds.Lane.start(Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), U.U(n), Ds.Which.of(U.U(n), Groups(g), One()), turns) == Some{As.Begin(U.U(n), Zeros(), turns)} : Maybe<&2, Ln.Lane>}:
  -t9 = Begin.from(U.U(n), Zeros(), turns, Tt.vars.shader(), Ck.A(Ma.Machine.shader()), Tt.ids.shader(), Sh.Ids.var(Tt.ids.shader(), Tt.vars.shader()))
  +t8 = Ma.Machine.shader()
  +t7 = Tt.ids.shader()
  -t6 = Begin.lane(U.U(n), Zeros(), turns, Ck.Label(), Ck.start.count())
  +t5 = Sh.Ids.var(t7, Tt.vars.shader())
  -t4 = As.Begin(U.U(n), Zeros(), turns)
  -t3 = St.Number(U.U(n), Zeros())
  -t2 = Started.with(Some{t3}, Ck.Code(), U.U(n), turns)
  -t1 = Ds.Lane.start(Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), U.U(n), Ds.Which.of(U.U(n), Groups(g), One()), turns)
  +v = Ds.Which.input(Ds.Which.of(U.U(n), Groups(g), One()), 28)
  %Equal.trans(Maybe<&2, Ln.Lane>, Started(Some{t3}, U.U(n), turns), t2, Some{t4}, {==}, (%Equal.trans(Maybe<&2, Ln.Lane>, Started.with(Some{t3}, Ds.Code.of(St.of.shader()), U.U(n), turns), Some{t9}, Some{t4}, (%Equal.sym(Maybe<&2, Sx.Fun>, Ln.Code.fun(Ds.Code.of(St.of.shader()), 13), Some{Tt.Shader.main(t8)}, {==}) : {Maybe.bind(&2, Sx.Fun, Ln.Lane, _, g3 => Maybe.map(&2, Ln.Lane, Ln.Lane, l22 => Ln.Lane.root(l22), Ln.Lane.call(g3, Nil{}, Ds.Lane.new(U.U(n), Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, t3), turns), 0))) == Some{t9} : Maybe<&2, Ln.Lane>}; begin.main(t8, U.U(n), Zeros(), turns)), (%Equal.trans(Ln.Lane, Begin.from(U.U(n), Zeros(), turns, Ma.Vars.count(), Ck.A(t8), Ck.Ids(), Ck.Label()), t6, t4, {==}, Equal.trans(Ln.Lane, t6, Begin.lane(U.U(n), Zeros(), turns, Ck.Label(), As.Head()), t4, Equal.cong(Tt.Tail, Ln.Lane, tail => Begin.lane(U.U(n), Zeros(), turns, Ck.Label(), tail), Ck.start.count(), As.Head(), {==}), {==})) : {Some{t9} == Some{_} : Maybe<&2, Ln.Lane>}; %{(-t1 = Begin.from(U.U(n), Zeros(), turns, Ma.Vars.count(), Ck.A(t8), Ck.Ids(), Ck.Label()); %Equal.sym(U32, Tt.vars.shader(), Ma.Vars.count(), begin.vars(Unit{})) : {Begin.from(U.U(n), Zeros(), turns, _, Ck.A(t8), t7, t5) == t1 : Ln.Lane}; %Equal.sym(Sh.Ids, t7, Ck.Ids(), Equal.sym(Sh.Ids, Ck.Ids(), t7, Ck.ids.unfold(Unit{}))) : {Begin.from(U.U(n), Zeros(), turns, Ma.Vars.count(), Ck.A(t8), _, t5) == t1 : Ln.Lane}; %Equal.sym(U32, t5, Ck.Label(), (%Equal.sym(U32, Ck.Label(), Sh.Ids.var(Ck.Ids(), Ma.Vars.count()), Ck.label.unfold(Unit{})) : {t5 == _ : U32}; %begin.vars(Unit{}) : {t5 == Sh.Ids.var(Ck.Ids(), _) : U32}; Equal.cong(Sh.Ids, U32, ids => Sh.Ids.var(ids, Tt.vars.shader()), t7, Ck.Ids(), Equal.sym(Sh.Ids, Ck.Ids(), t7, Ck.ids.unfold(Unit{}))))) : {Begin.from(U.U(n), Zeros(), turns, Ma.Vars.count(), Ck.A(t8), Ck.Ids(), _) == t1 : Ln.Lane}; {==}) : {Begin.from(U.U(n), Zeros(), turns, Tt.vars.shader(), Ck.A(t8), t7, t5) == Begin.from(U.U(n), Zeros(), turns, Ma.Vars.count(), Ck.A(t8), Ck.Ids(), Ck.Label()) : Ln.Lane}} : {Some{t9} == Some{_} : Maybe<&2, Ln.Lane>}; {==})) : {t2 == _ : Maybe<&2, Ln.Lane>}; %St.tree.open(Unit{}) : {t2 == Started.with(Some{t3}, Ds.Code.of(_), U.U(n), turns) : Maybe<&2, Ln.Lane>}; %St.code.open(Unit{}) : {t2 == Started.with(Some{t3}, _, U.U(n), turns) : Maybe<&2, Ln.Lane>}; {==})) : {t1 == _ : Maybe<&2, Ln.Lane>}
  %number(n, g, h) : {t1 == Started(_, U.U(n), turns) : Maybe<&2, Ln.Lane>}
  %By.maybe(Sx.Val, v, v2 => {Maybe.bind(&2, Tr.Tree<Sx.Val>, Ln.Lane, Maybe.bind(&2, Sx.Val, Tr.Tree<Sx.Val>, v2, x2 => Some{Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, x2)}), vs2 => Maybe.bind(&2, Sx.Fun, Ln.Lane, Ln.Code.fun(Ck.Code(), 13), g2 => Maybe.map(&2, Ln.Lane, Ln.Lane, l2 => Ln.Lane.root(l2), Ln.Lane.call(g2, Nil{}, Ds.Lane.new(U.U(n), vs2, turns), 0)))) == Started(v2, U.U(n), turns) : Maybe<&2, Ln.Lane>}, {==}, _ => {==}) : {t1 == _ : Maybe<&2, Ln.Lane>}
  {==}

def less.nat(+a: U32, +b: U32, h: K.Yes(U32.is_lt(a, b))) -> L.Le(1n+U32.to_nat(a), U32.to_nat(b)):
  K.lt.le(U32.to_nat(a), U32.to_nat(b), (%Nt.lt.to(a, b) : K.Yes(_); h))

# All lanes
# ---------

# k lanes from the number n on
def Later(k: Nat, +n: Nat, +turns: Nat) -> List<&2, Ln.Lane>:
  match k:
    case 0n:
      Nil{}
    case 1n+p:
      Con{As.Begin(U.U(n), Zeros(), turns), Later(p, 1n+n, turns)}

def Bounds(k: Nat) -> List<&2, Nat>:
  match k:
    case 0n:
      Nil{}
    case 1n+p:
      Con{71n, Bounds(p)}

def sum(k: Nat) -> {Od.Sum(Bounds(k)) == Nat.mul(k, 71n) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %sum(p) : {Nat.add(71n, Od.Sum(Bounds(p))) == Nat.add(71n, _) : Nat}
      {==}

def Both(+a: Maybe<&2, Ln.Lane>, +b: Maybe<&2, List<&2, Ln.Lane>>) -> Maybe<&2, List<&2, Ln.Lane>>:
  Maybe.bind(&2, Ln.Lane, List<&2, Ln.Lane>, a, l => Maybe.map(&2, List<&2, Ln.Lane>, List<&2, Ln.Lane>, ls => Con{l, ls}, b))

def next.fits(+p: Nat, +n: Nat, +m: Nat, h: L.Le(Nat.add(1n+p, n), m)) -> L.Le(1n+n, m):
  K.le.trans(1n+n, 1n+Nat.add(p, n), m, Li.le.up(p, n), h)

def size(+words: Nat) -> {Ds.Module.size(Ck.Tree(words)) == One() : Sx.Three}:
  {==}

def later.con(+p: Nat, +n: Nat, +turns: Nat) -> {Con{As.Begin(U.U(n), Zeros(), turns), Later(p, 1n+n, turns)} == Later(1n+p, n, turns) : List<&2, Ln.Lane>}:
  {==}

def lanes(k: Nat, +words: Nat, +n: Nat, +g: U32, +turns: Nat, +h: L.Le(Nat.add(k, n), U32.to_nat(g))) ->
  {Ds.Lanes.new(k, U.U(n), Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), Groups(g), turns) == Some{Later(k, n, turns)} : Maybe<&2, List<&2, Ln.Lane>>}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      -t3 = As.Begin(U.U(n), Zeros(), turns)
      -t6 = Both(Some{t3}, Some{Later(p, 1n+n, turns)})
      +t2 = Ck.Tree(words)
      +t4 = Ds.Code.of(t2)
      +t5 = Ds.Lanes.new(p, U.U(1n+n), t2, t4, Groups(g), turns)
      -t1 = Ds.Lanes.new(1n+p, U.U(n), t2, t4, Groups(g), turns)
      +a = Ds.Lane.start(t2, t4, U.U(n), Ds.Which.of(U.U(n), Groups(g), One()), turns)
      +b = t5
      %Equal.trans(Maybe<&2, List<&2, Ln.Lane>>, Both(Some{t3}, b), t6, Some{Later(1n+p, n, turns)},
            (%lanes(p, words, 1n+n, g, turns, (%Equal.sym(Nat, Nat.add(p, 1n+n), 1n+Nat.add(p, n), K.add.succ(p, n)) : L.Le(_, U32.to_nat(g)); h)) : {Both(Some{t3}, b) == Both(Some{t3}, _) : Maybe<&2, List<&2, Ln.Lane>>}; {==}),
            (%later.con(p, n, turns) : {t6 == Some{_} : Maybe<&2, List<&2, Ln.Lane>>}; {==})) : {t1 == _ : Maybe<&2, List<&2, Ln.Lane>>}
      %start(words, n, g, turns, next.fits(p, n, U32.to_nat(g), h)) : {t1 == Both(_, b) : Maybe<&2, List<&2, Ln.Lane>>}
      (%size(words) : {t1 == Both(Ds.Lane.start(t2, t4, U.U(n), Ds.Which.of(U.U(n), Groups(g), _), turns), t5) : Maybe<&2, List<&2, Ln.Lane>>}; %{{==} : {U32.inc(U.U(n)) == U.U(1n+n) : U32}} : {t1 == Both(Ds.Lane.start(t2, t4, U.U(n), Ds.Which.of(U.U(n), Groups(g), Ds.Module.size(t2)), turns), Ds.Lanes.new(p, _, t2, t4, Groups(g), turns)) : Maybe<&2, List<&2, Ln.Lane>>}; {==})

def later.quiet(k: Nat, +n: Nat, +g: U32, +turns: Nat, +h: L.Le(Nat.add(k, 1n+n), U32.to_nat(g)), +e: L.Le(71n, turns)) -> Od.Quiets(Bounds(k), Ck.Code(), Later(k, 1n+n, turns)):
  match k:
    case 0n:
      Unit{}
    case 1n++p:
      ((%K.le.sub(71n, turns, e) : Od.Quiet(71n, Ck.Code(), As.Begin(U.U(1n+n), Zeros(), _)); Ot.quiet(U.U(1n+n), Zeros(), Nat.sub(turns, 71n), {\{U32: +w => h2 => By.bool.of(Cmp.is_eq(Word.cmp(32n, w, Word.zero(32n))), b => K.Yes(Bool.not(b)), e2 => K.ff(K.Yes(False{}), (%W.eq.word(32n, w, Word.zero(32n), W.is_eq.cmp(Word.cmp(32n, w, Word.zero(32n)), e2)) : K.Yes(U32.is_lt(0, U32{_})); h2)), e2 => {==}); \{}} : @n2: U32 -> @h2: K.Yes(U32.is_lt(0, n2)) -> K.Yes(As.Other(n2))}(U.U(1n+n), (%Equal.sym(Bool, U32.is_lt(0, U.U(1n+n)), Nat.is_lt(0n, U32.to_nat(U.U(1n+n))), Nt.lt.to(0, U.U(1n+n))) : K.Yes(_); %Equal.sym(Nat, U32.to_nat(U.U(1n+n)), 1n+n, U321.to.from(1n+n, fits.less(1n+n, U32.to_nat(g), next.fits(p, 1n+n, U32.to_nat(g), h), Dou.fits.u32(g)))) : K.Yes(Nat.is_lt(0n, _)); {==})))),
        later.quiet(p, 1n+n, g, turns, (%Equal.sym(Nat, Nat.add(p, 2n+n), 1n+Nat.add(p, 1n+n), K.add.succ(p, 1n+n)) : L.Le(_, U32.to_nat(g)); h), e))

# LAW: when the lane 0, alone, ends within k0 steps and leaves the buffers t, the dispatch does the same, for each number of
# groups and in each order
def dispatch(+words: Nat, +g: U32, +turns: Nat, +bs: Mm.Buffers, +order: List<&2, Nat>, +k0: Nat, +t: Mm.Buffers, +l0: Ln.Lane, +z: K.Yes(U32.is_lt(0, g)), +h: L.Le(71n, turns),
  +e: {Ds.Lane.start(Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), 0, Ds.Which.of(0, Groups(g), One()), turns) == Some{l0} : Maybe<&2, Ln.Lane>},
  x: L.Goes(k0, Ds.Code.of(Ck.Tree(words)), t, l0, Mm.Buffers.settle(bs))) ->
  Od.Done(Nat.add(k0, Nat.mul(K.pred(U32.to_nat(g)), 71n)), Ds.Code.of(Ck.Tree(words)), t, Ds.Run.new(Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), Groups(g), turns, bs), order):
  -t7 = Ds.Three.all(Groups(g))
  +t5 = As.Begin(0, Zeros(), turns)
  +t3 = Mm.Buffers.settle(bs)
  +t2 = Ck.Tree(words)
  +t4 = Ds.Code.of(t2)
  -t9 = Ds.Run.new(t2, t4, Groups(g), turns, bs)
  -t1: Ds.Run = Ds.Run.on{Later(U32.to_nat(g), 0n, turns), t3}
  +c = t4
  +first = K.some.inj(Ln.Lane, l0, t5, (%e : {_ == Some{t5} : Maybe<&2, Ln.Lane>}; (%Equal.sym(U32, 0, 0, {==}) : {Ds.Lane.start(t2, t4, _, Ds.Which.of(_, Groups(g), One()), turns) == Some{As.Begin(_, Zeros(), turns)} : Maybe<&2, Ln.Lane>}; start(words, 0n, g, turns, less.nat(0, g, z)))))
  %Equal.sym(Ds.Run, t9, t1, (+l = lanes(U32.to_nat(g), words, 0n, g, turns, (%Equal.sym(Nat, Nat.add(U32.to_nat(g), 0n), U32.to_nat(g), K.add.zero(U32.to_nat(g))) : L.Le(_, U32.to_nat(g)); K.le.refl(U32.to_nat(g)))); %Equal.sym(Ds.Run, t9, Ds.Run.start(Ds.Lanes.new(U32.to_nat(U32.mul(t7, Ds.Three.all(Ds.Module.size(t2)))), 0, t2, t4, Groups(g), turns), bs), {==}) : {_ == t1 : Ds.Run}; %Equal.sym(Sx.Three, Ds.Module.size(t2), One(), size(words)) : {Ds.Run.start(Ds.Lanes.new(U32.to_nat(U32.mul(t7, Ds.Three.all(_))), 0, t2, t4, Groups(g), turns), bs) == t1 : Ds.Run}; %Equal.sym(U32, U32.mul(t7, Ds.Three.all(One())), g, (+n = U32.to_nat(g); %U321.back(g) : {U32.mul(U32.mul(_, 1), 1) == _ : U32}; %Equal.sym(U32, U32.mul(U.U(n), 1), U.U(n), times.one(n, Dou.fits.u32(g))) : {U32.mul(_, 1) == U.U(n) : U32}; times.one(n, Dou.fits.u32(g)))) : {Ds.Run.start(Ds.Lanes.new(U32.to_nat(_), 0, t2, t4, Groups(g), turns), bs) == t1 : Ds.Run}; %Equal.sym(U32, 0, 0, {==}) : {Ds.Run.start(Ds.Lanes.new(U32.to_nat(g), _, t2, t4, Groups(g), turns), bs) == t1 : Ds.Run}; %Equal.sym(Maybe<&2, List<&2, Ln.Lane>>, Ds.Lanes.new(U32.to_nat(g), U.U(0n), t2, t4, Groups(g), turns), Some{Later(U32.to_nat(g), 0n, turns)}, l) : {Ds.Run.start(_, bs) == t1 : Ds.Run}; {==})) : Od.Done(Nat.add(k0, Nat.mul(K.pred(U32.to_nat(g)), 71n)), c, t, _, order)
  By.nat.of(U32.to_nat(g), m => @+z2: L.Le(1n, m) -> Od.Done(Nat.add(k0, Nat.mul(K.pred(m), 71n)), c, t, Ds.Run.on{Later(m, 0n, turns), t3}, order), +e2 => +z2 => K.ff(Od.Done(Nat.add(k0, Nat.mul(K.pred(0n), 71n)), c, t, Ds.Run.on{Later(0n, 0n, turns), t3}, order), z2), +p => e2 => z2 => (-t8 = Later(1n+p, 0n, turns); (+t6 = Later(p, 1n, turns); (%sum(p) : Od.Done(Nat.add(k0, _), c, t, Ds.Run.on{t8, t3}, order); %{(%Equal.sym(U32, 0, 0, {==}) : {Con{As.Begin(_, Zeros(), turns), t6} == t8 : List<&2, Ln.Lane>}; later.con(p, 0n, turns)) : {Con{t5, t6} == t8 : List<&2, Ln.Lane>}} : Od.Done(Nat.add(k0, Od.Sum(Bounds(p))), c, t, Ds.Run.on{_, t3}, order); Od.ends(Nat.add(k0, Od.Sum(Bounds(p))), c, t, Ds.Run.on{Con{t5, t6}, t3}, order, Inl{(k0, (Bounds(p), (((%first : L.Goes(k0, c, t, _, t3); x), K.le.refl(Nat.add(k0, Od.Sum(Bounds(p))))), (%Equal.sym(Ln.Code, c, Ck.Code(), code(words)) : Od.Quiets(Bounds(p), _, t6); later.quiet(p, 0n, g, turns, (%Equal.sym(Nat, Nat.add(p, 1n), 1n+Nat.add(p, 0n), K.add.succ(p, 0n)) : L.Le(_, U32.to_nat(g)); %Equal.sym(Nat, Nat.add(p, 0n), p, K.add.zero(p)) : L.Le(1n+_, U32.to_nat(g)); %Equal.sym(Nat, U32.to_nat(g), 1n+p, e2) : L.Le(1n+p, _); K.le.refl(1n+p)), h)))))})))))(less.nat(0, g, z))
