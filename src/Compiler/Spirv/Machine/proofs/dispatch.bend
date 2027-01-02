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

# A dispatch of the machine
# =========================

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Fits(+n: Nat) -> Data:
  Yes(N.fits(32n, n))

# Numbers
# -------

def by.one(+n: Nat) -> K.P2({Nat.div(n, 1n) == n : Nat}, {Nat.mod(n, 1n) == 0n : Nat}):
  Dv.divmod.of(n, n, 0n, 0n, (Equal.sym(Nat, Nat.add(Nat.mul(n, 1n), 0n), n, Equal.trans(Nat, Nat.add(Nat.mul(n, 1n), 0n), Nat.mul(n, 1n), n, K.add.zero(Nat.mul(n, 1n)), Li.mul.one(n))), {==}))

def back(+n: U32) -> {U.U(U32.to_nat(n)) == n : U32}:
  Nt.from.to(n)

def div.nat(+a: Nat, +b: Nat, +q: Nat, ha: Fits(a), hb: Fits(b), e: {Nat.div(a, b) == q : Nat}) -> {U32.div(U.U(a), U.U(b)) == U.U(q) : U32}:
  Equal.trans(U32, U32.div(U.U(a), U.U(b)), U.U(Nat.div(a, b)), U.U(q), Dv.u32.div(a, b, ha, hb), Equal.cong(Nat, U32, x => U.U(x), Nat.div(a, b), q, e))

def mod.nat(+a: Nat, +b: Nat, +q: Nat, ha: Fits(a), hb: Fits(b), e: {Nat.mod(a, b) == q : Nat}) -> {U32.mod(U.U(a), U.U(b)) == U.U(q) : U32}:
  Equal.trans(U32, U32.mod(U.U(a), U.U(b)), U.U(Nat.mod(a, b)), U.U(q), Dv.u32.mod(a, b, ha, hb), Equal.cong(Nat, U32, x => U.U(x), Nat.mod(a, b), q, e))

def times.one(+n: Nat, +h: Fits(n)) -> {U32.mul(U.U(n), 1) == U.U(n) : U32}:
  %Equal.sym(U32, U.U(n), U32{N.from(32n, n)}, N.u32.from(n)) : {U32.mul(_, 1) == _ : U32}
  Equal.cong(Word(32n), U32, w => U32{w}, Word.mul(32n, N.from(32n, n), N.from(32n, 1n)), N.from(32n, n),
    Equal.trans(Word(32n), Word.mul(32n, N.from(32n, n), N.from(32n, 1n)), N.from(32n, Nat.mul(n, 1n)), N.from(32n, n), U.mul(32n, n, 1n, h),
      Equal.cong(Nat, Word(32n), x => N.from(32n, x), Nat.mul(n, 1n), n, Li.mul.one(n))))

def fits.less(+n: Nat, +g: Nat, +h: L.Le(1n+n, g), +f: Fits(g)) -> Fits(n):
  N.fits.le(32n, n, g, K.le.trans(n, 1n+n, g, K.le.succ(n, n, K.le.refl(n)), h), f)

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
  Equal.trans(Maybe<&2, Sx.Val>, Some{Ds.Three.val(Seen(U32.div(U.U(n), 1), U32.mod(U.U(n), 1), g))}, Some{Ds.Three.val(Sx.Three{U.U(n), 0, 0})}, Some{St.Number(U.U(n), Zeros())},
    Equal.cong(Sx.Three, Maybe<&2, Sx.Val>, x => Some{Ds.Three.val(x)}, Seen(U32.div(U.U(n), 1), U32.mod(U.U(n), 1), g), Sx.Three{U.U(n), 0, 0}, (%back(g) : {Seen(U32.div(U.U(n), 1), U32.mod(U.U(n), 1), _) == Sx.Three{U.U(n), 0, 0} : Sx.Three}; By.nat(U32.to_nat(g), g2 => @h2: L.Le(1n+n, g2) -> @f: Fits(g2) -> {Seen(U32.div(U.U(n), 1), U32.mod(U.U(n), 1), U.U(g2)) == Sx.Three{U.U(n), 0, 0} : Sx.Three}, h2 => f => K.ff({Seen(U32.div(U.U(n), 1), U32.mod(U.U(n), 1), 0) == Sx.Three{U.U(n), 0, 0} : Sx.Three}, h2), +c => +h2 => +f => (+g3 = fits.less(n, 1n+c, h2, f); %Equal.sym(U32, U32.div(U.U(n), 1), U.U(n), div.nat(n, 1n, n, g3, {==}, K.p2.fst({Nat.div(n, 1n) == n : Nat}, {Nat.mod(n, 1n) == 0n : Nat}, by.one(n)))) : {Seen(_, U32.mod(U.U(n), 1), U.U(1n+c)) == Sx.Three{U.U(n), 0, 0} : Sx.Three}; %Equal.sym(U32, U32.mod(U.U(n), 1), 0, mod.nat(n, 1n, 0n, g3, {==}, K.p2.snd({Nat.div(n, 1n) == n : Nat}, {Nat.mod(n, 1n) == 0n : Nat}, by.one(n)))) : {Seen(U.U(n), _, U.U(1n+c)) == Sx.Three{U.U(n), 0, 0} : Sx.Three}; (%Equal.sym(U32, U32.mul(U.U(1n+c), 1), U.U(1n+c), times.one(1n+c, f)) : {Sx.Three{U32.add(U32.mul(U32.mod(U.U(n), U.U(1n+c)), 1), 0), U32.add(U32.mul(U32.mod(U32.div(U.U(n), U.U(1n+c)), 1), 1), 0), U32.add(U32.mul(U32.div(U.U(n), _), 1), 0)} == Sx.Three{U.U(n), 0, 0} : Sx.Three}; %Equal.sym(U32, U32.div(U.U(n), U.U(1n+c)), 0, div.nat(n, 1n+c, 0n, g3, f, K.p2.fst({Nat.div(n, 1n+c) == 0n : Nat}, {Nat.mod(n, 1n+c) == n : Nat}, Dv.over(n, c, h2)))) : {Sx.Three{U32.add(U32.mul(U32.mod(U.U(n), U.U(1n+c)), 1), 0), U32.add(U32.mul(U32.mod(_, 1), 1), 0), U32.add(U32.mul(_, 1), 0)} == Sx.Three{U.U(n), 0, 0} : Sx.Three}; %Equal.sym(U32, U32.mod(U.U(n), U.U(1n+c)), U.U(n), mod.nat(n, 1n+c, n, g3, f, K.p2.snd({Nat.div(n, 1n+c) == 0n : Nat}, {Nat.mod(n, 1n+c) == n : Nat}, Dv.over(n, c, h2)))) : {Sx.Three{U32.add(U32.mul(_, 1), 0), 0, 0} == Sx.Three{U.U(n), 0, 0} : Sx.Three}; %Equal.sym(U32, U32.mul(U.U(n), 1), U.U(n), times.one(n, g3)) : {Sx.Three{U32.add(_, 0), 0, 0} == Sx.Three{U.U(n), 0, 0} : Sx.Three}; Equal.cong(U32, Sx.Three, x22 => Sx.Three{x22, 0, 0}, U32.add(U.U(n), 0), U.U(n), Equal.trans(U32, U32.add(U.U(n), 0), U.U(Nat.add(n, 0n)), U.U(n), U.add(n, 0n), Equal.cong(Nat, U32, x3 => U.U(x3), Nat.add(n, 0n), n, K.add.zero(n)))))))(h)(Nt.to.fits(g)))),
    Equal.cong(Sx.Val, Maybe<&2, Sx.Val>, x => Some{x}, Sx.Val.parts{[Vl.U32.val(U.U(n)), Vl.U32.val(0), Vl.U32.val(0)]}, St.Number(U.U(n), Zeros()), {\{U32: _ => {==}; \{}} : @x2: U32 -> {Sx.Val.parts{[Vl.U32.val(x2), Vl.U32.val(0), Vl.U32.val(0)]} == St.Number(x2, Zeros()) : Sx.Val}}(U.U(n))))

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
    Ln.Lane.call(Tt.Shader.main(s), Nil{}, Ds.Lane.new(n, Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(n, more)), turns), 0))
    == Some{Begin.from(n, more, turns, Tt.Shader.vars(s), Ck.A(s), Tt.Shader.ids(s), Sh.Ids.var(Tt.Shader.ids(s), Tt.Shader.vars(s)))} : Maybe<&2, Ln.Lane>}:
  match s:
    case Sh.Shader{+vars, +a, +t, +b, +c}:
      {\{Tt.Tail: _ => _ => _ => {==}; \{}} : @tail2: Tt.Tail -> {Maybe.map(&2, Ln.Lane, Ln.Lane, l3 => Ln.Lane.root(l3), Ln.Lane.call(Sx.Fun{13, Tt.Ty.main(), Nil{}, Con{Tt.Tail.block(Sh.Ids.var(Tt.Shader.ids(s), vars), tail2), S.Shader.rest(a, t, b, c, Tt.Shader.ids(s), Sh.Ids.var(Tt.Shader.ids(s), vars))}}, Nil{}, Ds.Lane.new(n, Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(n, more)), turns), 0)) == Some{Begin.lane(n, more, turns, Sh.Ids.var(Tt.Shader.ids(s), vars), tail2)} : Maybe<&2, Ln.Lane>}}(Tt.Tail.start(vars, Tt.Shader.ids(s), S.Shader.first(a, Tt.Shader.ids(s), Sh.Ids.var(Tt.Shader.ids(s), vars))))

def begin.vars(-u: Unit) -> {Tt.Shader.vars(Ma.Machine.shader()) == Ma.Vars.count() : U32}:
  {==}

def begin.from.rw(+n: U32, +more: List<&2, Sx.Val>, +turns: Nat, +v1: U32, +v2: U32, +a: Sh.Code, +i1: Sh.Ids, +i2: Sh.Ids, +l1: U32, +l2: U32,
  ev: {v1 == v2 : U32}, ei: {i1 == i2 : Sh.Ids}, el: {l1 == l2 : U32}) ->
  {Begin.from(n, more, turns, v1, a, i1, l1) == Begin.from(n, more, turns, v2, a, i2, l2) : Ln.Lane}:
  %Equal.sym(U32, v1, v2, ev) : {Begin.from(n, more, turns, _, a, i1, l1) == Begin.from(n, more, turns, v2, a, i2, l2) : Ln.Lane}
  %Equal.sym(Sh.Ids, i1, i2, ei) : {Begin.from(n, more, turns, v2, a, _, l1) == Begin.from(n, more, turns, v2, a, i2, l2) : Ln.Lane}
  %Equal.sym(U32, l1, l2, el) : {Begin.from(n, more, turns, v2, a, i2, _) == Begin.from(n, more, turns, v2, a, i2, l2) : Ln.Lane}
  {==}

# the module's number of words is not in its code
def code(+words: Nat) -> {Ds.Code.of(Ck.Tree(words)) == Ck.Code() : Ln.Code}:
  {==}

def start(+words: Nat, +n: Nat, +g: U32, +turns: Nat, +h: L.Le(1n+n, U32.to_nat(g))) ->
  {Ds.Lane.start(Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), U.U(n), Ds.Which.of(U.U(n), Groups(g), One()), turns) == Some{As.Begin(U.U(n), Zeros(), turns)} : Maybe<&2, Ln.Lane>}:
  +v = Ds.Which.input(Ds.Which.of(U.U(n), Groups(g), One()), 28)
  Equal.trans(Maybe<&2, Ln.Lane>, Ds.Lane.start(Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), U.U(n), Ds.Which.of(U.U(n), Groups(g), One()), turns), Started(v, U.U(n), turns), Some{As.Begin(U.U(n), Zeros(), turns)},
    Equal.trans(Maybe<&2, Ln.Lane>, Ds.Lane.start(Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), U.U(n), Ds.Which.of(U.U(n), Groups(g), One()), turns),
      Maybe.bind(&2, Tr.Tree<Sx.Val>, Ln.Lane, Maybe.bind(&2, Sx.Val, Tr.Tree<Sx.Val>, v, x => Some{Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, x)}),
        vs => Maybe.bind(&2, Sx.Fun, Ln.Lane, Ln.Code.fun(Ck.Code(), 13), f => Maybe.map(&2, Ln.Lane, Ln.Lane, l => Ln.Lane.root(l), Ln.Lane.call(f, Nil{}, Ds.Lane.new(U.U(n), vs, turns), 0)))),
      Started(v, U.U(n), turns), {==}, By.maybe(Sx.Val, v, v2 => {Maybe.bind(&2, Tr.Tree<Sx.Val>, Ln.Lane, Maybe.bind(&2, Sx.Val, Tr.Tree<Sx.Val>, v2, x2 => Some{Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, x2)}), vs2 => Maybe.bind(&2, Sx.Fun, Ln.Lane, Ln.Code.fun(Ck.Code(), 13), g2 => Maybe.map(&2, Ln.Lane, Ln.Lane, l2 => Ln.Lane.root(l2), Ln.Lane.call(g2, Nil{}, Ds.Lane.new(U.U(n), vs2, turns), 0)))) == Started(v2, U.U(n), turns) : Maybe<&2, Ln.Lane>}, {==}, _ => {==})),
    Equal.trans(Maybe<&2, Ln.Lane>, Started(v, U.U(n), turns), Started(Some{St.Number(U.U(n), Zeros())}, U.U(n), turns), Some{As.Begin(U.U(n), Zeros(), turns)},
      Equal.cong(Maybe<&2, Sx.Val>, Maybe<&2, Ln.Lane>, x => Started(x, U.U(n), turns), v, Some{St.Number(U.U(n), Zeros())}, number(n, g, h)), Equal.trans(Maybe<&2, Ln.Lane>, Started(Some{St.Number(U.U(n), Zeros())}, U.U(n), turns), Started.with(Some{St.Number(U.U(n), Zeros())}, Ck.Code(), U.U(n), turns), Some{As.Begin(U.U(n), Zeros(), turns)}, {==}, Equal.trans(Maybe<&2, Ln.Lane>, Started.with(Some{St.Number(U.U(n), Zeros())}, Ck.Code(), U.U(n), turns), Started.with(Some{St.Number(U.U(n), Zeros())}, Ds.Code.of(St.Mod.of(Ma.Machine.shader(), Tt.Shader.ks(Ma.Machine.shader()))), U.U(n), turns), Some{As.Begin(U.U(n), Zeros(), turns)}, Equal.cong(Ln.Code, Maybe<&2, Ln.Lane>, c => Started.with(Some{St.Number(U.U(n), Zeros())}, c, U.U(n), turns), Ck.Code(), Ds.Code.of(St.Mod.of(Ma.Machine.shader(), Tt.Shader.ks(Ma.Machine.shader()))), Equal.trans(Ln.Code, Ck.Code(), Ds.Code.of(Ck.Tree(0n)), Ds.Code.of(St.Mod.of(Ma.Machine.shader(), Tt.Shader.ks(Ma.Machine.shader()))), St.code.open(Unit{}), Equal.cong(Sx.Module, Ln.Code, m => Ds.Code.of(m), Ck.Tree(0n), St.Mod.of(Ma.Machine.shader(), Tt.Shader.ks(Ma.Machine.shader())), St.tree.open(Unit{})))), Equal.trans(Maybe<&2, Ln.Lane>, Started.with(Some{St.Number(U.U(n), Zeros())}, Ds.Code.of(St.Mod.of(Ma.Machine.shader(), Tt.Shader.ks(Ma.Machine.shader()))), U.U(n), turns), Some{Begin.from(U.U(n), Zeros(), turns, Tt.Shader.vars(Ma.Machine.shader()), Ck.A(Ma.Machine.shader()), Tt.Shader.ids(Ma.Machine.shader()), Sh.Ids.var(Tt.Shader.ids(Ma.Machine.shader()), Tt.Shader.vars(Ma.Machine.shader())))}, Some{As.Begin(U.U(n), Zeros(), turns)}, (%Equal.sym(Maybe<&2, Sx.Fun>, Ln.Code.fun(Ds.Code.of(St.Mod.of(Ma.Machine.shader(), Tt.Shader.ks(Ma.Machine.shader()))), 13), Some{Tt.Shader.main(Ma.Machine.shader())}, {==}) : {Maybe.bind(&2, Sx.Fun, Ln.Lane, _, g3 => Maybe.map(&2, Ln.Lane, Ln.Lane, l22 => Ln.Lane.root(l22), Ln.Lane.call(g3, Nil{}, Ds.Lane.new(U.U(n), Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(U.U(n), Zeros())), turns), 0))) == Some{Begin.from(U.U(n), Zeros(), turns, Tt.Shader.vars(Ma.Machine.shader()), Ck.A(Ma.Machine.shader()), Tt.Shader.ids(Ma.Machine.shader()), Sh.Ids.var(Tt.Shader.ids(Ma.Machine.shader()), Tt.Shader.vars(Ma.Machine.shader())))} : Maybe<&2, Ln.Lane>}; begin.main(Ma.Machine.shader(), U.U(n), Zeros(), turns)), Equal.cong(Ln.Lane, Maybe<&2, Ln.Lane>, l3 => Some{l3}, Begin.from(U.U(n), Zeros(), turns, Tt.Shader.vars(Ma.Machine.shader()), Ck.A(Ma.Machine.shader()), Tt.Shader.ids(Ma.Machine.shader()), Sh.Ids.var(Tt.Shader.ids(Ma.Machine.shader()), Tt.Shader.vars(Ma.Machine.shader()))), As.Begin(U.U(n), Zeros(), turns), Equal.trans(Ln.Lane, Begin.from(U.U(n), Zeros(), turns, Tt.Shader.vars(Ma.Machine.shader()), Ck.A(Ma.Machine.shader()), Tt.Shader.ids(Ma.Machine.shader()), Sh.Ids.var(Tt.Shader.ids(Ma.Machine.shader()), Tt.Shader.vars(Ma.Machine.shader()))), Begin.from(U.U(n), Zeros(), turns, Ma.Vars.count(), Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label()), As.Begin(U.U(n), Zeros(), turns), begin.from.rw(U.U(n), Zeros(), turns, Tt.Shader.vars(Ma.Machine.shader()), Ma.Vars.count(), Ck.A(Ma.Machine.shader()), Tt.Shader.ids(Ma.Machine.shader()), Ck.Ids(), Sh.Ids.var(Tt.Shader.ids(Ma.Machine.shader()), Tt.Shader.vars(Ma.Machine.shader())), Ck.Label(), begin.vars(Unit{}), Equal.sym(Sh.Ids, Ck.Ids(), Tt.Shader.ids(Ma.Machine.shader()), Ck.ids.unfold(Unit{})), Equal.trans(U32, Sh.Ids.var(Tt.Shader.ids(Ma.Machine.shader()), Tt.Shader.vars(Ma.Machine.shader())), Sh.Ids.var(Ck.Ids(), Tt.Shader.vars(Ma.Machine.shader())), Ck.Label(), Equal.cong(Sh.Ids, U32, ids => Sh.Ids.var(ids, Tt.Shader.vars(Ma.Machine.shader())), Tt.Shader.ids(Ma.Machine.shader()), Ck.Ids(), Equal.sym(Sh.Ids, Ck.Ids(), Tt.Shader.ids(Ma.Machine.shader()), Ck.ids.unfold(Unit{}))), Equal.trans(U32, Sh.Ids.var(Ck.Ids(), Tt.Shader.vars(Ma.Machine.shader())), Sh.Ids.var(Ck.Ids(), Ma.Vars.count()), Ck.Label(), Equal.cong(U32, U32, v3 => Sh.Ids.var(Ck.Ids(), v3), Tt.Shader.vars(Ma.Machine.shader()), Ma.Vars.count(), begin.vars(Unit{})), Equal.sym(U32, Ck.Label(), Sh.Ids.var(Ck.Ids(), Ma.Vars.count()), Ck.label.unfold(Unit{}))))), Equal.trans(Ln.Lane, Begin.from(U.U(n), Zeros(), turns, Ma.Vars.count(), Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label()), Begin.lane(U.U(n), Zeros(), turns, Ck.Label(), Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label()))), As.Begin(U.U(n), Zeros(), turns), {==}, Equal.trans(Ln.Lane, Begin.lane(U.U(n), Zeros(), turns, Ck.Label(), Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label()))), Begin.lane(U.U(n), Zeros(), turns, Ck.Label(), As.Head()), As.Begin(U.U(n), Zeros(), turns), Equal.cong(Tt.Tail, Ln.Lane, tail => Begin.lane(U.U(n), Zeros(), turns, Ck.Label(), tail), Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label())), As.Head(), {==}), {==})))))))))

def less.nat(+a: U32, +b: U32, h: Yes(U32.is_lt(a, b))) -> L.Le(1n+U32.to_nat(a), U32.to_nat(b)):
  K.lt.le(U32.to_nat(a), U32.to_nat(b), (%Nt.lt.to(a, b) : Yes(_); h))

def nought() -> {U.U(0n) == 0 : U32}:
  {==}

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
      Equal.cong(Nat, Nat, x => Nat.add(71n, x), Od.Sum(Bounds(p)), Nat.mul(p, 71n), sum(p))

def Both(+a: Maybe<&2, Ln.Lane>, +b: Maybe<&2, List<&2, Ln.Lane>>) -> Maybe<&2, List<&2, Ln.Lane>>:
  Maybe.bind(&2, Ln.Lane, List<&2, Ln.Lane>, a, l => Maybe.map(&2, List<&2, Ln.Lane>, List<&2, Ln.Lane>, ls => Con{l, ls}, b))

def next.fits(+p: Nat, +n: Nat, +m: Nat, h: L.Le(Nat.add(1n+p, n), m)) -> L.Le(1n+n, m):
  K.le.trans(1n+n, 1n+Nat.add(p, n), m, Dv.le.right(p, n), h)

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
      +a = Ds.Lane.start(Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), U.U(n), Ds.Which.of(U.U(n), Groups(g), One()), turns)
      +b = Ds.Lanes.new(p, U.U(1n+n), Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), Groups(g), turns)
      Equal.trans(Maybe<&2, List<&2, Ln.Lane>>, Ds.Lanes.new(1n+p, U.U(n), Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), Groups(g), turns), Both(a, b), Some{Later(1n+p, n, turns)}, (%size(words) : {Ds.Lanes.new(1n+p, U.U(n), Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), Groups(g), turns) == Both(Ds.Lane.start(Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), U.U(n), Ds.Which.of(U.U(n), Groups(g), _), turns), Ds.Lanes.new(p, U.U(1n+n), Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), Groups(g), turns)) : Maybe<&2, List<&2, Ln.Lane>>}; %{{==} : {U32.inc(U.U(n)) == U.U(1n+n) : U32}} : {Ds.Lanes.new(1n+p, U.U(n), Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), Groups(g), turns) == Both(Ds.Lane.start(Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), U.U(n), Ds.Which.of(U.U(n), Groups(g), Ds.Module.size(Ck.Tree(words))), turns), Ds.Lanes.new(p, _, Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), Groups(g), turns)) : Maybe<&2, List<&2, Ln.Lane>>}; {==}),
        Equal.trans(Maybe<&2, List<&2, Ln.Lane>>, Both(a, b), Both(Some{As.Begin(U.U(n), Zeros(), turns)}, b), Some{Later(1n+p, n, turns)},
          Equal.cong(Maybe<&2, Ln.Lane>, Maybe<&2, List<&2, Ln.Lane>>, x => Both(x, b), a, Some{As.Begin(U.U(n), Zeros(), turns)}, start(words, n, g, turns, next.fits(p, n, U32.to_nat(g), h))),
          Equal.trans(Maybe<&2, List<&2, Ln.Lane>>, Both(Some{As.Begin(U.U(n), Zeros(), turns)}, b), Both(Some{As.Begin(U.U(n), Zeros(), turns)}, Some{Later(p, 1n+n, turns)}), Some{Later(1n+p, n, turns)},
            Equal.cong(Maybe<&2, List<&2, Ln.Lane>>, Maybe<&2, List<&2, Ln.Lane>>, x => Both(Some{As.Begin(U.U(n), Zeros(), turns)}, x), b, Some{Later(p, 1n+n, turns)},
              lanes(p, words, 1n+n, g, turns, (%Equal.sym(Nat, Nat.add(p, 1n+n), 1n+Nat.add(p, n), K.add.succ(p, n)) : L.Le(_, U32.to_nat(g)); h))),
            (%later.con(p, n, turns) : {Both(Some{As.Begin(U.U(n), Zeros(), turns)}, Some{Later(p, 1n+n, turns)}) == Some{_} : Maybe<&2, List<&2, Ln.Lane>>}; {==}))))

def later.quiet(k: Nat, +n: Nat, +g: U32, +turns: Nat, +h: L.Le(Nat.add(k, 1n+n), U32.to_nat(g)), +e: L.Le(71n, turns)) -> Od.Quiets(Bounds(k), Ck.Code(), Later(k, 1n+n, turns)):
  match k:
    case 0n:
      Unit{}
    case 1n++p:
      ((%K.le.sub(71n, turns, e) : Od.Quiet(71n, Ck.Code(), As.Begin(U.U(1n+n), Zeros(), _)); Ot.quiet(U.U(1n+n), Zeros(), Nat.sub(turns, 71n), {\{U32: +w => h2 => By.bool.of(Cmp.is_eq(Word.cmp(32n, w, Word.zero(32n))), b => Yes(Bool.not(b)), e2 => K.ff({False{} == True{} : Bool}, (%W.eq.word(32n, w, Word.zero(32n), W.is_eq.cmp(Word.cmp(32n, w, Word.zero(32n)), e2)) : Yes(U32.is_lt(0, U32{_})); h2)), e2 => {==}); \{}} : @n2: U32 -> @h2: Yes(U32.is_lt(0, n2)) -> Yes(As.Other(n2))}(U.U(1n+n), (%Equal.sym(Bool, U32.is_lt(0, U.U(1n+n)), Nat.is_lt(0n, U32.to_nat(U.U(1n+n))), Nt.lt.to(0, U.U(1n+n))) : Yes(_); %Equal.sym(Nat, U32.to_nat(U.U(1n+n)), 1n+n, U321.to.from(1n+n, fits.less(1n+n, U32.to_nat(g), next.fits(p, 1n+n, U32.to_nat(g), h), Nt.to.fits(g)))) : Yes(Nat.is_lt(0n, _)); {==})))),
        later.quiet(p, 1n+n, g, turns, (%Equal.sym(Nat, Nat.add(p, 2n+n), 1n+Nat.add(p, 1n+n), K.add.succ(p, 1n+n)) : L.Le(_, U32.to_nat(g)); h), e))

# LAW: when the lane 0, alone, ends within k0 steps and leaves the buffers t, the dispatch does the same, for each number of
# groups and in each order
def dispatch(+words: Nat, +g: U32, +turns: Nat, +bs: Mm.Buffers, +order: List<&2, Nat>, +k0: Nat, +t: Mm.Buffers, +l0: Ln.Lane, +z: Yes(U32.is_lt(0, g)), +h: L.Le(71n, turns),
  +e: {Ds.Lane.start(Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), 0, Ds.Which.of(0, Groups(g), One()), turns) == Some{l0} : Maybe<&2, Ln.Lane>},
  x: L.Goes(k0, Ds.Code.of(Ck.Tree(words)), t, l0, Mm.Buffers.settle(bs))) ->
  Od.Done(Nat.add(k0, Nat.mul(K.pred(U32.to_nat(g)), 71n)), Ds.Code.of(Ck.Tree(words)), t, Ds.Run.new(Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), Groups(g), turns, bs), order):
  +c = Ds.Code.of(Ck.Tree(words))
  +first = K.some.inj(Ln.Lane, l0, As.Begin(0, Zeros(), turns), Equal.trans(Maybe<&2, Ln.Lane>, Some{l0}, Ds.Lane.start(Ck.Tree(words), c, 0, Ds.Which.of(0, Groups(g), One()), turns), Some{As.Begin(0, Zeros(), turns)},
    Equal.sym(Maybe<&2, Ln.Lane>, Ds.Lane.start(Ck.Tree(words), c, 0, Ds.Which.of(0, Groups(g), One()), turns), Some{l0}, e), (%nought() : {Ds.Lane.start(Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), _, Ds.Which.of(_, Groups(g), One()), turns) == Some{As.Begin(_, Zeros(), turns)} : Maybe<&2, Ln.Lane>}; start(words, 0n, g, turns, less.nat(0, g, z)))))
  %Equal.sym(Ds.Run, Ds.Run.new(Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), Groups(g), turns, bs), Ds.Run.on{Later(U32.to_nat(g), 0n, turns), Mm.Buffers.settle(bs)}, (+l = lanes(U32.to_nat(g), words, 0n, g, turns, (%Equal.sym(Nat, Nat.add(U32.to_nat(g), 0n), U32.to_nat(g), K.add.zero(U32.to_nat(g))) : L.Le(_, U32.to_nat(g)); K.le.refl(U32.to_nat(g)))); %Equal.sym(Ds.Run, Ds.Run.new(Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), Groups(g), turns, bs), Ds.Run.start(Ds.Lanes.new(U32.to_nat(U32.mul(Ds.Three.all(Groups(g)), Ds.Three.all(Ds.Module.size(Ck.Tree(words))))), 0, Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), Groups(g), turns), bs), {==}) : {_ == Ds.Run.on{Later(U32.to_nat(g), 0n, turns), Mm.Buffers.settle(bs)} : Ds.Run}; %Equal.sym(Sx.Three, Ds.Module.size(Ck.Tree(words)), One(), size(words)) : {Ds.Run.start(Ds.Lanes.new(U32.to_nat(U32.mul(Ds.Three.all(Groups(g)), Ds.Three.all(_))), 0, Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), Groups(g), turns), bs) == Ds.Run.on{Later(U32.to_nat(g), 0n, turns), Mm.Buffers.settle(bs)} : Ds.Run}; %Equal.sym(U32, U32.mul(Ds.Three.all(Groups(g)), Ds.Three.all(One())), g, (+n = U32.to_nat(g); %back(g) : {U32.mul(U32.mul(_, 1), 1) == _ : U32}; %Equal.sym(U32, U32.mul(U.U(n), 1), U.U(n), times.one(n, Nt.to.fits(g))) : {U32.mul(_, 1) == U.U(n) : U32}; times.one(n, Nt.to.fits(g)))) : {Ds.Run.start(Ds.Lanes.new(U32.to_nat(_), 0, Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), Groups(g), turns), bs) == Ds.Run.on{Later(U32.to_nat(g), 0n, turns), Mm.Buffers.settle(bs)} : Ds.Run}; %nought() : {Ds.Run.start(Ds.Lanes.new(U32.to_nat(g), _, Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), Groups(g), turns), bs) == Ds.Run.on{Later(U32.to_nat(g), 0n, turns), Mm.Buffers.settle(bs)} : Ds.Run}; %Equal.sym(Maybe<&2, List<&2, Ln.Lane>>, Ds.Lanes.new(U32.to_nat(g), U.U(0n), Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), Groups(g), turns), Some{Later(U32.to_nat(g), 0n, turns)}, l) : {Ds.Run.start(_, bs) == Ds.Run.on{Later(U32.to_nat(g), 0n, turns), Mm.Buffers.settle(bs)} : Ds.Run}; {==})) : Od.Done(Nat.add(k0, Nat.mul(K.pred(U32.to_nat(g)), 71n)), c, t, _, order)
  By.nat.of(U32.to_nat(g), m => @+z2: L.Le(1n, m) -> Od.Done(Nat.add(k0, Nat.mul(K.pred(m), 71n)), c, t, Ds.Run.on{Later(m, 0n, turns), Mm.Buffers.settle(bs)}, order), +e2 => +z2 => K.ff(Od.Done(Nat.add(k0, Nat.mul(K.pred(0n), 71n)), c, t, Ds.Run.on{Later(0n, 0n, turns), Mm.Buffers.settle(bs)}, order), z2), +p => +e2 => +z2 => (%sum(p) : Od.Done(Nat.add(k0, _), c, t, Ds.Run.on{Later(1n+p, 0n, turns), Mm.Buffers.settle(bs)}, order); %{(%nought() : {Con{As.Begin(_, Zeros(), turns), Later(p, 1n, turns)} == Later(1n+p, 0n, turns) : List<&2, Ln.Lane>}; later.con(p, 0n, turns)) : {Con{As.Begin(0, Zeros(), turns), Later(p, 1n, turns)} == Later(1n+p, 0n, turns) : List<&2, Ln.Lane>}} : Od.Done(Nat.add(k0, Od.Sum(Bounds(p))), c, t, Ds.Run.on{_, Mm.Buffers.settle(bs)}, order); Od.any_order(k0, Bounds(p), c, t, As.Begin(0, Zeros(), turns), Later(p, 1n, turns), Mm.Buffers.settle(bs), order, (%first : L.Goes(k0, c, t, _, Mm.Buffers.settle(bs)); x), (%Equal.sym(Ln.Code, c, Ck.Code(), code(words)) : Od.Quiets(Bounds(p), _, Later(p, 1n, turns)); later.quiet(p, 0n, g, turns, (%Equal.sym(Nat, Nat.add(p, 1n), 1n+Nat.add(p, 0n), K.add.succ(p, 0n)) : L.Le(_, U32.to_nat(g)); %Equal.sym(Nat, Nat.add(p, 0n), p, K.add.zero(p)) : L.Le(1n+_, U32.to_nat(g)); %Equal.sym(Nat, U32.to_nat(g), 1n+p, e2) : L.Le(1n+p, _); K.le.refl(1n+p)), h)))))(less.nat(0, g, z))
