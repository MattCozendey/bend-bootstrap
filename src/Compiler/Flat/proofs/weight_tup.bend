# flat: a pair
# ============
#
# The law tup of weight_spec.bend. When the raw codes of both parts are constants, the pair is
# one constant, and the bytes of the two constants bound it (Cheap).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../../Shared/proofs/lin.bend as Li
import ./bytes.bend as By
import ./weight_nums.bend as Nu
import ./weight_place.bend as Pc
import ./weight_low.bend as Lo
import ./weight_two.bend as Tw
import ./weight_spec.bend as Ws

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Mask() -> Data:
  List<&2, Bool>

# Constants
# ---------

# the pairs of the constant m cost at most n bytes in a function of any size
def Cheap(m: Maybe<&2, Cd.Val>, +n: Nat) -> Data:
  match m:
    case Some{+v}:
      K.P2({Nat.is_le(By.Lit.cost(v, 1n, 2n), n) == True{} : Bool}, K.P2({Nat.is_le(By.Lit.cost(v, 2n, 3n), n) == True{} : Bool}, {Nat.is_le(By.Lit.cost(v, 5n, 5n), n) == True{} : Bool}))
    case None{}:
      Unit

def lit.cheap(s: Mask(), +x: Cd.Val, +v: Nat, go: Pc.Claims(Nil{}, None{}, False{}, 0n, s, Cd.Code.lit{x}, v)) -> Cheap(Some{x}, v):
  match s:
    case Nil{}:
      (g1, g2) = go
      (g3, g4) = g2
      (Li.lin([By.Lit.cost(x, 1n, 2n), v], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n24()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{0n}}}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n264()}}}], Li.Ex.v{0n}, Li.Ex.v{1n}, {==}, (g1(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 0n, False{}, ({==}, {==})), {==})), (Li.lin([By.Lit.cost(x, 2n, 3n), v], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n26()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{0n}}}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n320()}}}], Li.Ex.v{0n}, Li.Ex.v{1n}, {==}, (g3(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 0n, False{}, ({==}, {==})), {==})), Li.lin([By.Lit.cost(x, 5n, 5n), v], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n31()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{0n}}}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n280()}}}], Li.Ex.v{0n}, Li.Ex.v{1n}, {==}, (g4(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 0n, False{}, ({==}, {==})), {==}))))
    case Con{_, +r}:
      (g1, g2) = go
      (g3, g4) = g2
      (Li.lin([By.Lit.cost(x, 1n, 2n), Pc.Len(r), v], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n24()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{0n}}}, Li.Ex.by{Nu.n256(), Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n170()}}}], Li.Ex.v{0n}, Li.Ex.v{2n}, {==}, (g1(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 0n, False{}, ({==}, {==})), {==})), (Li.lin([By.Lit.cost(x, 2n, 3n), Pc.Len(r), v], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n26()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{0n}}}, Li.Ex.by{Nu.n256(), Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n192()}}}], Li.Ex.v{0n}, Li.Ex.v{2n}, {==}, (g3(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 0n, False{}, ({==}, {==})), {==})), Li.lin([By.Lit.cost(x, 5n, 5n), Pc.Len(r), v], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n31()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{0n}}}, Li.Ex.by{Nu.n256(), Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n238()}}}], Li.Ex.v{0n}, Li.Ex.v{2n}, {==}, (g4(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 0n, False{}, ({==}, {==})), {==}))))

def cheap(c: Cd.Code, +s: Mask(), +v: Nat, go: Pc.Claims(Nil{}, None{}, False{}, 0n, s, c, v)) -> Cheap(Nv.Code.const(c), v):
  match c:
    case Cd.Code.lit{+x}:
      lit.cheap(s, x, v, go)
    case Cd.Code.ret{Cd.Atom.lab{_}}:
      (K.le.of_zero(v), (K.le.of_zero(v), K.le.of_zero(v)))
    case Cd.Code.ret{Cd.Atom.rfl{}}:
      (K.le.of_zero(v), (K.le.of_zero(v), K.le.of_zero(v)))
    case Cd.Code.ret{Cd.Atom.loc{_}}:
      Unit{}
    case Cd.Code.ret{Cd.Atom.opq{}}:
      Unit{}
    case Cd.Code.ret{Cd.Atom.nil{}}:
      Unit{}
    case Cd.Code.ret{Cd.Atom.glo{_}}:
      Unit{}
    case Cd.Code.ret{Cd.Atom.bad{}}:
      Unit{}
    case Cd.Code.eval{_}:
      Unit{}
    case Cd.Code.app{_, _, _}:
      Unit{}
    case Cd.Code.apply{_, _, _}:
      Unit{}
    case Cd.Code.call{_, _}:
      Unit{}
    case Cd.Code.jump{_}:
      Unit{}
    case Cd.Code.push{_, _, _}:
      Unit{}
    case Cd.Code.tup{_, _, _, _}:
      Unit{}
    case Cd.Code.con{_, _, _}:
      Unit{}
    case Cd.Code.clo{_, _, _, _}:
      Unit{}
    case Cd.Code.exp{_, _, _}:
      Unit{}
    case Cd.Code.pap{_, _, _, _}:
      Unit{}
    case Cd.Code.open{_, _}:
      Unit{}
    case Cd.Code.split{_, _, _}:
      Unit{}
    case Cd.Code.unpair{_, _}:
      Unit{}
    case Cd.Code.data{_, _}:
      Unit{}
    case Cd.Code.mat{_, _, _, _}:
      Unit{}
    case Cd.Code.case{_, _, _, _, _}:
      Unit{}
    case Cd.Code.rfl{_, _}:
      Unit{}
    case Cd.Code.min{_, _}:
      Unit{}
    case Cd.Code.cut{_, _}:
      Unit{}
    case Cd.Code.more{_, _, _}:
      Unit{}
    case Cd.Code.stuck{}:
      Unit{}

def pair.le(z: Pc.Size, +x: Cd.Val, +y: Cd.Val, +v: Nat, +w: Nat, +k: Nat, hx: Cheap(Some{x}, v), hy: Cheap(Some{y}, w), hk: {Nat.is_le(k, 6n) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Nat.add(21n, Nat.add(Pc.Size.r(z), Pc.Size.o(z))), Nat.add(Nat.mul(2n, k), Nat.add(Nat.add(53n, Nat.add(Nat.mul(6n, Pc.Size.r(z)), Nat.mul(4n, Pc.Size.o(z)))), Nat.add(By.Lit.cost(x, Pc.Size.r(z), Pc.Size.o(z)), By.Lit.cost(y, Pc.Size.r(z), Pc.Size.o(z)))))), 0n)), 
    Nat.add(Nat.add(576n, Nat.add(v, w)), Pc.Low.pot(False{}, Nil{}, z))) == True{} : Bool}:
  match z:
    case Pc.Size.small{}:
      (x1, _) = hx
      (y1, _) = hy
      Li.lin([By.Lit.cost(x, 1n, 2n), v, By.Lit.cost(y, 1n, 2n), w, k], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n24()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{Nu.n67()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}}}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n576()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}, Li.Ex.k{Nu.n160()}}, {==}, (x1, (y1, (hk, {==}))))
    case Pc.Size.mid{}:
      (_, x2) = hx
      (x1, _) = x2
      (_, y2) = hy
      (y1, _) = y2
      Li.lin([By.Lit.cost(x, 2n, 3n), v, By.Lit.cost(y, 2n, 3n), w, k], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n26()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{Nu.n77()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}}}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n576()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}, Li.Ex.k{Nu.n164()}}, {==}, (x1, (y1, (hk, {==}))))
    case Pc.Size.large{}:
      (_, x2) = hx
      (_, x1) = x2
      (_, y2) = hy
      (_, y1) = y2
      Li.lin([By.Lit.cost(x, 5n, 5n), v, By.Lit.cost(y, 5n, 5n), w, k], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n31()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{Nu.n103()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}}}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n576()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}, Li.Ex.k{Nu.n176()}}, {==}, (x1, (y1, (hk, {==}))))

def pair.low(+q: Bk.Quan, +z: Pc.Size, +x: Cd.Val, +y: Cd.Val, +v: Nat, +w: Nat, +hx: Cheap(Some{x}, v), +hy: Cheap(Some{y}, w)) -> Pc.Low(False{}, Nil{}, Cd.Code.lit{Cd.Val.tup{q, x, y}}, Nat.add(576n, Nat.add(v, w)), z):
  +e => +k => +late => he => hk => pair.le(z, x, y, v, w, k, hx, hy, Lo.state.le(k, late, z, hk))

def pair.one(raw: Bool, +q: Bk.Quan, +z: Pc.Size, +x: Cd.Val, +y: Cd.Val, +v: Nat, +w: Nat, +hx: Cheap(Some{x}, v), +hy: Cheap(Some{y}, w)) ->
  Pc.Low(raw, Nil{}, Pc.Out.of(raw, Nv.Out.value(Nil{}, Cd.Code.lit{Cd.Val.tup{q, x, y}})), Nat.add(576n, Nat.add(v, w)), z):
  match raw:
    case False{}:
      pair.low(q, z, x, y, v, w, hx, hy)
    case True{}:
      Lo.low.up(Nil{}, Cd.Code.lit{Cd.Val.tup{q, x, y}}, Nat.add(576n, Nat.add(v, w)), z, pair.low(q, z, x, y, v, w, hx, hy))

# Two parts that run
# ------------------

def at.size(-s: Mask(), -c: Cd.Code, -v: Nat, z: Pc.Size, go: Pc.Claims(Nil{}, None{}, False{}, 0n, s, c, v)) -> Pc.Claim(Nil{}, None{}, False{}, 0n, s, c, v, z):
  match z:
    case Pc.Size.small{}:
      (g, _) = go
      g
    case Pc.Size.mid{}:
      (_, h) = go
      (g, _) = h
      g
    case Pc.Size.large{}:
      (_, h) = go
      (_, g) = h
      g

def pair.runs(+q: Bk.Quan, +z: Pc.Size, +sa: Mask(), +ca: Cd.Code, +sb: Mask(), +cb: Cd.Code, +v: Nat, +w: Nat, one: Pc.Claims(Nil{}, None{}, False{}, 0n, sa, ca, v), two: Pc.Claims(Nil{}, None{}, False{}, 0n, sb, cb, w)) ->
  Pc.Low(False{}, Nv.Mask.or(sa, sb), Nv.Code.wait(sb, sa, Nv.Code.then(Cd.Code.pair_b(q), cb), ca), Nat.add(576n, Nat.add(v, w)), z):
  +f = Nv.Code.then(Cd.Code.pair_b(q), cb)
  Tw.two(z, sb, sa, f, ca, v, w, 231n, 576n, Tw.then.own(sb, Cd.Code.pair_b(q), cb, w, 135n, two, {==}), {==}, at.size(sa, ca, v, z, one))

# the code of the first part, when it is no constant
def pick(d: Bool, -sa: Mask(), -ca: Cd.Code, -ra: Cd.Code, -aa: Cd.Code, -pa: Nv.Spine, -v: Nat, one: Pc.Claims(Nil{}, None{}, False{}, 0n, sa, Pc.Out.of(d, Nv.Out{sa, ca, ra, aa, pa}), v)) -> Pc.Claims(Nil{}, None{}, False{}, 0n, sa, Nv.Code.pick(d, ca, ra), v):
  match d:
    case False{}:
      one
    case True{}:
      one

def pair.two(raw: Bool, +z: Pc.Size, +q: Bk.Quan, +sa: Mask(), +ca: Cd.Code, +ra: Cd.Code, -aa: Cd.Code, -pa: Nv.Spine, +sb: Mask(), +cb: Cd.Code, +rb: Cd.Code, -ab: Cd.Code, -pb: Nv.Spine, +v: Nat, +w: Nat,
  one: Pc.Claims(Nil{}, None{}, False{}, 0n, sa, Pc.Out.of(Bool.or(raw, Cd.Quan.is_dead(q)), Nv.Out{sa, ca, ra, aa, pa}), v), two: Pc.Claims(Nil{}, None{}, False{}, 0n, sb, Pc.Out.of(raw, Nv.Out{sb, cb, rb, ab, pb}), w)) ->
  Pc.Low(raw, Nv.Mask.or(sa, sb), Pc.Out.of(raw, Nv.Tup.out.of(None{}, q, sa, ca, ra, sb, cb, rb)), Nat.add(576n, Nat.add(v, w)), z):
  match raw:
    case False{}:
      +d = Cd.Quan.is_dead(q)
      pair.runs(q, z, sa, Nv.Code.pick(d, ca, ra), sb, cb, v, w, pick(d, sa, ca, ra, aa, pa, v, one), two)
    case True{}:
      +c = Nv.Code.wait(sb, sa, Nv.Code.then(Cd.Code.pair_b(q), rb), ra)
      Lo.low.up(Nv.Mask.or(sa, sb), c, Nat.add(576n, Nat.add(v, w)), z, pair.runs(q, z, sa, ra, sb, rb, v, w, one, two))

# a and b: the constants that the two parts are
def pair.any(q: Bk.Quan, a: Maybe<&2, Cd.Val>, b: Maybe<&2, Cd.Val>, +raw: Bool, +z: Pc.Size, +sa: Mask(), +ca: Cd.Code, +ra: Cd.Code, -aa: Cd.Code, -pa: Nv.Spine, +sb: Mask(), +cb: Cd.Code, +rb: Cd.Code, -ab: Cd.Code, -pb: Nv.Spine, +v: Nat, +w: Nat, +ha: Cheap(a, v), +hb: Cheap(b, w),
  one: Pc.Claims(Nil{}, None{}, False{}, 0n, sa, Pc.Out.of(Bool.or(raw, Cd.Quan.is_dead(q)), Nv.Out{sa, ca, ra, aa, pa}), v), two: Pc.Claims(Nil{}, None{}, False{}, 0n, sb, Pc.Out.of(raw, Nv.Out{sb, cb, rb, ab, pb}), w)) ->
  Pc.Low(raw, Pc.Out.needs(Nv.Tup.out.of(Nv.Tup.const(q, a, b), q, sa, ca, ra, sb, cb, rb)), Pc.Out.of(raw, Nv.Tup.out.of(Nv.Tup.const(q, a, b), q, sa, ca, ra, sb, cb, rb)), Nat.add(576n, Nat.add(v, w)), z):
  match q a b:
    case Bk.Quan.Q1{} Some{+x} Some{+y}:
      pair.one(raw, Bk.Quan.Q1{}, z, x, y, v, w, ha, hb)
    case Bk.Quan.Q2{} Some{+x} Some{+y}:
      pair.one(raw, Bk.Quan.Q2{}, z, x, y, v, w, ha, hb)
    case Bk.Quan.Q0{} Some{_} Some{_}:
      pair.two(raw, z, Bk.Quan.Q0{}, sa, ca, ra, aa, pa, sb, cb, rb, ab, pb, v, w, one, two)
    case Bk.Quan.Q0{} Some{_} None{}:
      pair.two(raw, z, Bk.Quan.Q0{}, sa, ca, ra, aa, pa, sb, cb, rb, ab, pb, v, w, one, two)
    case Bk.Quan.Q0{} None{} Some{_}:
      pair.two(raw, z, Bk.Quan.Q0{}, sa, ca, ra, aa, pa, sb, cb, rb, ab, pb, v, w, one, two)
    case Bk.Quan.Q0{} None{} None{}:
      pair.two(raw, z, Bk.Quan.Q0{}, sa, ca, ra, aa, pa, sb, cb, rb, ab, pb, v, w, one, two)
    case Bk.Quan.Q1{} None{} None{}:
      pair.two(raw, z, Bk.Quan.Q1{}, sa, ca, ra, aa, pa, sb, cb, rb, ab, pb, v, w, one, two)
    case Bk.Quan.Q1{} None{} Some{_}:
      pair.two(raw, z, Bk.Quan.Q1{}, sa, ca, ra, aa, pa, sb, cb, rb, ab, pb, v, w, one, two)
    case Bk.Quan.Q1{} Some{_} None{}:
      pair.two(raw, z, Bk.Quan.Q1{}, sa, ca, ra, aa, pa, sb, cb, rb, ab, pb, v, w, one, two)
    case Bk.Quan.Q2{} None{} None{}:
      pair.two(raw, z, Bk.Quan.Q2{}, sa, ca, ra, aa, pa, sb, cb, rb, ab, pb, v, w, one, two)
    case Bk.Quan.Q2{} None{} Some{_}:
      pair.two(raw, z, Bk.Quan.Q2{}, sa, ca, ra, aa, pa, sb, cb, rb, ab, pb, v, w, one, two)
    case Bk.Quan.Q2{} Some{_} None{}:
      pair.two(raw, z, Bk.Quan.Q2{}, sa, ca, ra, aa, pa, sb, cb, rb, ab, pb, v, w, one, two)

def Ws.tup(z, q, raw, x, y, v, w, one, two, raw_one, raw_two):
  match x y:
    case Nv.Out{+sa, +ca, +ra, +aa, +pa} Nv.Out{+sb, +cb, +rb, +ab, +pb}:
      pair.any(q, Nv.Code.const(ra), Nv.Code.const(rb), raw, z, sa, ca, ra, aa, pa, sb, cb, rb, ab, pb, v, w, cheap(ra, sa, v, raw_one), cheap(rb, sb, w, raw_two), one, two)
