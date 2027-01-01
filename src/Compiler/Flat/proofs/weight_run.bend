# flat: calls that run their parts first
# ======================================
#
# The laws run and run_list of weight_spec.bend. The arguments of a call wait in a list, and
# the frame that makes the call takes it apart, one after the other. For each argument it costs
# less than the 150 bytes that the claim for the list keeps (call.block).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../../Shared/proofs/lin.bend as L
import ./bytes.bend as By
import ./weight_nums.bend as Nu
import ./weight_place.bend as Pc
import ./weight_low.bend as Lo
import ./weight_spec.bend as Ws
import ./weight_two.bend as Tw

def Mask() -> Data:
  List<&2, Bool>

def Env() -> Data:
  List<&2, By.Know>

def Atoms() -> Data:
  List<&2, Cd.Atom>

def Name() -> Data:
  List<&2, Word(8n)>

# Numbers
# -------

# the ones that weight_nums.bend has not
def n51() -> Nat:
  51n

def n60() -> Nat:
  60n

def n84() -> Nat:
  84n

def n93() -> Nat:
  95n

def n104() -> Nat:
  104n

def n150() -> Nat:
  150n

def n350() -> Nat:
  350n

def n444() -> Nat:
  444n

# Prices
# ------

# each value of the environment takes at most 8 bytes
def Cheap(env: Env(), +r: Nat) -> Data:
  match env:
    case Nil{}:
      Unit
    case Con{x, rest}:
      K.P2({Nat.is_le(By.Price(x, r), 8n) == True{} : Bool}, Cheap(rest, r))

def at.le(env: Env(), i: Nat, +r: Nat, h: Cheap(env, r)) -> {Nat.is_le(By.Price(By.Know.or(List.get(&2, By.Know, env, i)), r), 8n) == True{} : Bool}:
  match env i:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      (a, _) = h
      a
    case Con{_, +rest} 1n+p:
      (_, b) = h
      at.le(rest, p, r, b)

def price.le(a: Cd.Atom, +env: Env(), +r: Nat, h: Cheap(env, r)) -> {Nat.is_le(By.Atom.price(a, env, r), 8n) == True{} : Bool}:
  match a:
    case Cd.Atom.loc{i}:
      at.le(env, i, r, h)
    case Cd.Atom.lab{_}:
      {==}
    case Cd.Atom.rfl{}:
      {==}
    case Cd.Atom.opq{}:
      {==}
    case Cd.Atom.nil{}:
      {==}
    case Cd.Atom.glo{_}:
      {==}
    case Cd.Atom.bad{}:
      {==}

def Many(as: Atoms()) -> Nat:
  List.length(&2, Cd.Atom, as)

# the list of the arguments, made anew
def args.le(as: Atoms(), z: Pc.Size, +env: Env(), +h: Cheap(env, Pc.Size.r(z))) -> {Nat.is_le(By.Args.cost(as, env, Pc.Size.r(z)), Nat.mul(Pc.Size.pick(z, 18n, 21n, 30n), Many(as))) == True{} : Bool}:
  match as z:
    case Nil{} Pc.Size.small{}:
      {==}
    case Con{+a, +rest} Pc.Size.small{}:
      L.le([By.Atom.price(a, env, 1n), By.Args.cost(rest, env, 1n), Many(rest)], [L.F{L.V{0n}, L.C{8n}}, L.F{L.V{1n}, L.M{18n, L.V{2n}}}], L.P{L.C{10n}, L.P{L.V{0n}, L.V{1n}}}, L.M{18n, L.P{L.C{1n}, L.V{2n}}}, (price.le(a, env, 1n, h), (args.le(rest, Pc.Size.small{}, env, h), {==})))
    case Nil{} Pc.Size.mid{}:
      {==}
    case Con{+a, +rest} Pc.Size.mid{}:
      L.le([By.Atom.price(a, env, 2n), By.Args.cost(rest, env, 2n), Many(rest)], [L.F{L.V{0n}, L.C{8n}}, L.F{L.V{1n}, L.M{21n, L.V{2n}}}], L.P{L.C{13n}, L.P{L.V{0n}, L.V{1n}}}, L.M{21n, L.P{L.C{1n}, L.V{2n}}}, (price.le(a, env, 2n, h), (args.le(rest, Pc.Size.mid{}, env, h), {==})))
    case Nil{} Pc.Size.large{}:
      {==}
    case Con{+a, +rest} Pc.Size.large{}:
      L.le([By.Atom.price(a, env, 5n), By.Args.cost(rest, env, 5n), Many(rest)], [L.F{L.V{0n}, L.C{8n}}, L.F{L.V{1n}, L.M{Nu.n30(), L.V{2n}}}], L.P{L.C{22n}, L.P{L.V{0n}, L.V{1n}}}, L.M{Nu.n30(), L.P{L.C{1n}, L.V{2n}}}, (price.le(a, env, 5n, h), (args.le(rest, Pc.Size.large{}, env, h), {==})))

# Two more values
# ---------------

def last.know(env: Env(), +x: By.Know, +y: By.Know) -> {List.get(&2, By.Know, By.Env.with(env, [x, y]), 1n+List.length(&2, By.Know, env)) == Some{y} : Maybe<&2, By.Know>}:
  match env:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      last.know(rest, x, y)

def with.len(env: Env(), +x: By.Know, +y: By.Know) -> {List.length(&2, By.Know, By.Env.with(env, [x, y])) == 2n+List.length(&2, By.Know, env) : Nat}:
  match env:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, By.Know, By.Env.with(rest, [x, y])), 2n+List.length(&2, By.Know, rest), with.len(rest, x, y))

def with.cheap(env: Env(), +x: By.Know, +y: By.Know, +r: Nat, h: Cheap(env, r), +hx: {Nat.is_le(By.Price(x, r), 8n) == True{} : Bool}, +hy: {Nat.is_le(By.Price(y, r), 8n) == True{} : Bool}) -> Cheap(By.Env.with(env, [x, y]), r):
  match env:
    case Nil{}:
      (hx, (hy, Unit{}))
    case Con{_, +rest}:
      (a, b) = h
      (a, with.cheap(rest, x, y, r, b, hx, hy))

def know.next(env: Env(), +n: Nat, +x: By.Know, +y: By.Know, +hn: {List.length(&2, By.Know, env) == n : Nat}) -> {By.Atom.know(Cd.Atom.loc{1n+n}, By.Env.with(env, [x, y])) == y : By.Know}:
  %hn : {By.Know.or(List.get(&2, By.Know, By.Env.with(env, [x, y]), 1n+_)) == y : By.Know}
  Equal.cong(Maybe<&2, By.Know>, By.Know, m => By.Know.or(m), List.get(&2, By.Know, By.Env.with(env, [x, y]), 1n+List.length(&2, By.Know, env)), Some{y}, last.know(env, x, y))

def len.next(env: Env(), +n: Nat, +x: By.Know, +y: By.Know, +hn: {List.length(&2, By.Know, env) == n : Nat}) -> {List.length(&2, By.Know, By.Env.with(env, [x, y])) == 2n+n : Nat}:
  %hn : {List.length(&2, By.Know, By.Env.with(env, [x, y])) == 2n+_ : Nat}
  with.len(env, x, y)

# The frame that makes the call
# -----------------------------

# it takes the list l of the arguments ds apart, when it has those of as already. n: how many
# values the environment has
def spine.le(ds: Mask(), z: Pc.Size, +l: Cd.Atom, +n: Nat, +nm: Name(), +as: Atoms(), +env: Env(), +w: Nat, +el: {By.Atom.know(l, env) == By.Know.at{w} : By.Know}, +hw: {Nat.is_le(w, 1n+Pc.Size.r(z)) == True{} : Bool}, +hn: {List.length(&2, By.Know, env) == n : Nat}, +hc: Cheap(env, Pc.Size.r(z))) ->
  {Nat.is_le(Pc.Cost(Nv.Spine.call(ds, l, n, nm, as), z, env, 6n, False{}), Nat.add(19n, Nat.add(Nat.mul(Pc.Size.pick(z, 18n, 21n, 30n), Many(as)), Nat.mul(Pc.Size.pick(z, 56n, 68n, 104n), Pc.Len(ds))))) == True{} : Bool}:
  match ds z:
    case Nil{} Pc.Size.small{}:
      L.le([By.Args.cost(as, env, 1n), Many(as)], [L.F{L.V{0n}, L.M{18n, L.V{1n}}}], L.P{L.C{13n}, L.P{L.C{0n}, L.P{L.C{6n}, L.V{0n}}}}, L.P{L.C{19n}, L.P{L.M{18n, L.V{1n}}, L.C{0n}}}, (args.le(as, Pc.Size.small{}, env, hc), {==}))
    case Nil{} Pc.Size.mid{}:
      L.le([By.Args.cost(as, env, 2n), Many(as)], [L.F{L.V{0n}, L.M{21n, L.V{1n}}}], L.P{L.C{13n}, L.P{L.C{0n}, L.P{L.C{6n}, L.V{0n}}}}, L.P{L.C{19n}, L.P{L.M{21n, L.V{1n}}, L.C{0n}}}, (args.le(as, Pc.Size.mid{}, env, hc), {==}))
    case Nil{} Pc.Size.large{}:
      L.le([By.Args.cost(as, env, 5n), Many(as)], [L.F{L.V{0n}, L.M{Nu.n30(), L.V{1n}}}], L.P{L.C{13n}, L.P{L.C{0n}, L.P{L.C{6n}, L.V{0n}}}}, L.P{L.C{19n}, L.P{L.M{Nu.n30(), L.V{1n}}, L.C{0n}}}, (args.le(as, Pc.Size.large{}, env, hc), {==}))
    case Con{+d, +rest} Pc.Size.small{}:
      %Equal.sym(By.Know, By.Atom.know(l, env), By.Know.at{w}, el) : {Nat.is_le(By.Open.cost(_, 1n, 2n, False{}, x => y => q => Pc.Cost(Nv.Spine.call(rest, Cd.Atom.loc{1n+n}, 2n+n, nm, Con{Nv.Atom.flag(d), Con{Cd.Atom.loc{n}, as}}), Pc.Size.small{}, By.Env.with(env, [x, y]), 6n, q)), Nat.add(19n, Nat.add(Nat.mul(18n, Many(as)), Nat.mul(56n, 1n+Pc.Len(rest))))) == True{} : Bool}
      L.le([w, Pc.Cost(Nv.Spine.call(rest, Cd.Atom.loc{1n+n}, 2n+n, nm, Con{Nv.Atom.flag(d), Con{Cd.Atom.loc{n}, as}}), Pc.Size.small{}, By.Env.with(env, [By.Know.at{2n}, By.Know.at{2n}]), 6n, False{}), Many(as), Pc.Len(rest)], [L.W{2n, L.V{0n}, L.C{2n}}, L.F{L.V{1n}, L.P{L.C{19n}, L.P{L.M{18n, L.P{L.C{1n}, L.P{L.C{1n}, L.V{2n}}}}, L.M{Nu.n56(), L.V{3n}}}}}], L.P{L.C{16n}, L.P{L.C{0n}, L.P{L.M{2n, L.V{0n}}, L.V{1n}}}}, L.P{L.C{19n}, L.P{L.M{18n, L.V{2n}}, L.M{Nu.n56(), L.P{L.C{1n}, L.V{3n}}}}}, (hw, (spine.le(rest, Pc.Size.small{}, Cd.Atom.loc{1n+n}, 2n+n, nm, Con{Nv.Atom.flag(d), Con{Cd.Atom.loc{n}, as}}, By.Env.with(env, [By.Know.at{2n}, By.Know.at{2n}]), 2n, know.next(env, n, By.Know.at{2n}, By.Know.at{2n}, hn), {==}, len.next(env, n, By.Know.at{2n}, By.Know.at{2n}, hn), with.cheap(env, By.Know.at{2n}, By.Know.at{2n}, 1n, hc, {==}, {==})), {==})))
    case Con{+d, +rest} Pc.Size.mid{}:
      %Equal.sym(By.Know, By.Atom.know(l, env), By.Know.at{w}, el) : {Nat.is_le(By.Open.cost(_, 2n, 3n, False{}, x => y => q => Pc.Cost(Nv.Spine.call(rest, Cd.Atom.loc{1n+n}, 2n+n, nm, Con{Nv.Atom.flag(d), Con{Cd.Atom.loc{n}, as}}), Pc.Size.mid{}, By.Env.with(env, [x, y]), 6n, q)), Nat.add(19n, Nat.add(Nat.mul(21n, Many(as)), Nat.mul(68n, 1n+Pc.Len(rest))))) == True{} : Bool}
      L.le([w, Pc.Cost(Nv.Spine.call(rest, Cd.Atom.loc{1n+n}, 2n+n, nm, Con{Nv.Atom.flag(d), Con{Cd.Atom.loc{n}, as}}), Pc.Size.mid{}, By.Env.with(env, [By.Know.at{3n}, By.Know.at{3n}]), 6n, False{}), Many(as), Pc.Len(rest)], [L.W{2n, L.V{0n}, L.C{3n}}, L.F{L.V{1n}, L.P{L.C{19n}, L.P{L.M{21n, L.P{L.C{1n}, L.P{L.C{1n}, L.V{2n}}}}, L.M{Nu.n68(), L.V{3n}}}}}], L.P{L.C{20n}, L.P{L.C{0n}, L.P{L.M{2n, L.V{0n}}, L.V{1n}}}}, L.P{L.C{19n}, L.P{L.M{21n, L.V{2n}}, L.M{Nu.n68(), L.P{L.C{1n}, L.V{3n}}}}}, (hw, (spine.le(rest, Pc.Size.mid{}, Cd.Atom.loc{1n+n}, 2n+n, nm, Con{Nv.Atom.flag(d), Con{Cd.Atom.loc{n}, as}}, By.Env.with(env, [By.Know.at{3n}, By.Know.at{3n}]), 3n, know.next(env, n, By.Know.at{3n}, By.Know.at{3n}, hn), {==}, len.next(env, n, By.Know.at{3n}, By.Know.at{3n}, hn), with.cheap(env, By.Know.at{3n}, By.Know.at{3n}, 2n, hc, {==}, {==})), {==})))
    case Con{+d, +rest} Pc.Size.large{}:
      %Equal.sym(By.Know, By.Atom.know(l, env), By.Know.at{w}, el) : {Nat.is_le(By.Open.cost(_, 5n, 5n, False{}, x => y => q => Pc.Cost(Nv.Spine.call(rest, Cd.Atom.loc{1n+n}, 2n+n, nm, Con{Nv.Atom.flag(d), Con{Cd.Atom.loc{n}, as}}), Pc.Size.large{}, By.Env.with(env, [x, y]), 6n, q)), Nat.add(19n, Nat.add(Nat.mul(30n, Many(as)), Nat.mul(104n, 1n+Pc.Len(rest))))) == True{} : Bool}
      L.le([w, Pc.Cost(Nv.Spine.call(rest, Cd.Atom.loc{1n+n}, 2n+n, nm, Con{Nv.Atom.flag(d), Con{Cd.Atom.loc{n}, as}}), Pc.Size.large{}, By.Env.with(env, [By.Know.at{6n}, By.Know.at{6n}]), 6n, False{}), Many(as), Pc.Len(rest)], [L.W{2n, L.V{0n}, L.C{6n}}, L.F{L.V{1n}, L.P{L.C{19n}, L.P{L.M{Nu.n30(), L.P{L.C{1n}, L.P{L.C{1n}, L.V{2n}}}}, L.M{n104(), L.V{3n}}}}}], L.P{L.C{Nu.n32()}, L.P{L.C{0n}, L.P{L.M{2n, L.V{0n}}, L.V{1n}}}}, L.P{L.C{19n}, L.P{L.M{Nu.n30(), L.V{2n}}, L.M{n104(), L.P{L.C{1n}, L.V{3n}}}}}, (hw, (spine.le(rest, Pc.Size.large{}, Cd.Atom.loc{1n+n}, 2n+n, nm, Con{Nv.Atom.flag(d), Con{Cd.Atom.loc{n}, as}}, By.Env.with(env, [By.Know.at{6n}, By.Know.at{6n}]), 6n, know.next(env, n, By.Know.at{6n}, By.Know.at{6n}, hn), {==}, len.next(env, n, By.Know.at{6n}, By.Know.at{6n}, hn), with.cheap(env, By.Know.at{6n}, By.Know.at{6n}, 5n, hc, {==}, {==})), {==})))

def Call(+nm: Name(), +dead: Bool, +e0: Bool, +rest: Mask()) -> Cd.Code:
  Nv.Spine.call(Con{dead, Con{e0, rest}}, Nv.Atom.e(), 1n, nm, Nil{})

# FACT: the claim for the list keeps enough for it
def call.block(+nm: Name(), +dead: Bool, +e0: Bool, +rest: Mask()) -> {Nat.is_le(Lo.Block(Call(nm, dead, e0, rest), [By.Know.at{2n}], 2n, 6n), Nat.add(43n, Nat.mul(150n, 1n+Pc.Len(rest)))) == True{} : Bool}:
  Lo.block.near(0n, Call(nm, dead, e0, rest), [By.Know.at{2n}], 2n, 6n, Nat.add(43n, Nat.mul(150n, 1n+Pc.Len(rest))),
    L.le([Pc.Cost(Call(nm, dead, e0, rest), Pc.Size.small{}, [By.Know.at{2n}], 6n, False{}), Pc.Len(rest)], [L.F{L.V{0n}, L.P{L.C{19n}, L.P{L.C{0n}, L.M{Nu.n56(), L.P{L.C{1n}, L.P{L.C{1n}, L.V{1n}}}}}}}], L.P{L.C{Nu.n42()}, L.P{L.C{4n}, L.V{0n}}}, L.P{L.C{43n}, L.M{n150(), L.P{L.C{1n}, L.V{1n}}}}, (spine.le(Con{dead, Con{e0, rest}}, Pc.Size.small{}, Nv.Atom.e(), 1n, nm, Nil{}, [By.Know.at{2n}], 2n, {==}, {==}, {==}, ({==}, Unit{})), {==})),
    L.le([Pc.Cost(Call(nm, dead, e0, rest), Pc.Size.mid{}, [By.Know.at{2n}], 6n, False{}), Pc.Len(rest)], [L.F{L.V{0n}, L.P{L.C{19n}, L.P{L.C{0n}, L.M{Nu.n68(), L.P{L.C{1n}, L.P{L.C{1n}, L.V{1n}}}}}}}], L.P{L.C{Nu.n47()}, L.P{L.C{4n}, L.V{0n}}}, L.P{L.C{Nu.n123()}, L.P{L.C{43n}, L.M{n150(), L.P{L.C{1n}, L.V{1n}}}}}, (spine.le(Con{dead, Con{e0, rest}}, Pc.Size.mid{}, Nv.Atom.e(), 1n, nm, Nil{}, [By.Know.at{2n}], 2n, {==}, {==}, {==}, ({==}, Unit{})), {==})),
    L.le([Pc.Cost(Call(nm, dead, e0, rest), Pc.Size.large{}, [By.Know.at{2n}], 6n, False{}), Pc.Len(rest)], [L.F{L.V{0n}, L.P{L.C{19n}, L.P{L.C{0n}, L.M{n104(), L.P{L.C{1n}, L.P{L.C{1n}, L.V{1n}}}}}}}], L.P{L.C{Nu.n61()}, L.P{L.C{4n}, L.V{0n}}}, L.P{L.C{Nu.n300()}, L.P{L.C{43n}, L.M{n150(), L.P{L.C{1n}, L.V{1n}}}}}, (spine.le(Con{dead, Con{e0, rest}}, Pc.Size.large{}, Nv.Atom.e(), 1n, nm, Nil{}, [By.Know.at{2n}], 2n, {==}, {==}, {==}, ({==}, Unit{})), {==})))

def Named(+nm: Name(), +dead: Bool) -> Cd.Code:
  Cd.Code.call{nm, [Nv.Atom.flag(dead), Cd.Atom.loc{0n}]}

def named.block(+nm: Name(), +dead: Bool) -> {Nat.is_le(Lo.Block(Named(nm, dead), [By.Know.at{2n}], 2n, 6n), 95n) == True{} : Bool}:
  {==}

# One argument
# ------------
#
# x: the code of the argument. The frame f below it takes its value.

def Push(+f: Cd.Code, +x: Cd.Code) -> Cd.Code:
  Cd.Code.push{f, Nil{}, x}

def push.low(s: Mask(), z: Pc.Size, +f: Cd.Code, +x: Cd.Code, +e: By.Know, +k: Nat, +late: Bool, +v: Nat, +w: Nat, +hb: {Nat.is_le(Lo.Block(f, [By.Know.at{2n}], 2n, 6n), 95n) == True{} : Bool}, +hk: {Nat.is_le(k, 6n) == True{} : Bool}, h: {Nat.is_le(Nat.add(320n, Nat.add(0n, Nat.add(Pc.Cost(x, z, [e], 1n+Pc.Size.r(z), True{}), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Nil{}, None{}, False{}, s, z))) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(320n, Nat.add(Pc.Cost(Push(f, x), z, [e], k, late), Pc.Charge(s))), Nat.add(Nat.add(576n, Nat.add(v, w)), Pc.Low.pot(False{}, s, z))) == True{} : Bool}:
  match s z:
    case Nil{} Pc.Size.small{}:
      L.le([Pc.Cost(x, Pc.Size.small{}, [e], 2n, True{}), w, k, Lo.Block(f, [By.Know.at{2n}], 2n, 6n), v], [L.F{L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.V{0n}, L.C{0n}}}}, L.P{L.V{1n}, L.C{Nu.n264()}}}, L.F{L.V{2n}, L.C{6n}}, L.F{L.V{3n}, L.C{n93()}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.C{Nu.n35()}, L.P{L.V{2n}, L.P{L.C{0n}, L.P{L.V{3n}, L.V{0n}}}}}, L.C{0n}}}, L.P{L.P{L.C{Nu.n576()}, L.P{L.V{4n}, L.V{1n}}}, L.C{Nu.n160()}}, (h, (hk, (hb, {==}))))
    case Nil{} Pc.Size.mid{}:
      L.le([Pc.Cost(x, Pc.Size.mid{}, [e], 3n, True{}), w, k, Lo.Block(f, [By.Know.at{2n}], 2n, 6n), v], [L.F{L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.V{0n}, L.C{0n}}}}, L.P{L.V{1n}, L.C{Nu.n320()}}}, L.F{L.V{2n}, L.C{6n}}, L.F{L.V{3n}, L.C{n93()}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.C{Nu.n41()}, L.P{L.V{2n}, L.P{L.C{0n}, L.P{L.V{3n}, L.V{0n}}}}}, L.C{0n}}}, L.P{L.P{L.C{Nu.n576()}, L.P{L.V{4n}, L.V{1n}}}, L.C{Nu.n164()}}, (h, (hk, (hb, {==}))))
    case Nil{} Pc.Size.large{}:
      L.le([Pc.Cost(x, Pc.Size.large{}, [e], 6n, True{}), w, k, Lo.Block(f, [By.Know.at{2n}], 2n, 6n), v], [L.F{L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.V{0n}, L.C{0n}}}}, L.P{L.V{1n}, L.C{Nu.n280()}}}, L.F{L.V{2n}, L.C{6n}}, L.F{L.V{3n}, L.C{n93()}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.C{Nu.n57()}, L.P{L.V{2n}, L.P{L.C{0n}, L.P{L.V{3n}, L.V{0n}}}}}, L.C{0n}}}, L.P{L.P{L.C{Nu.n576()}, L.P{L.V{4n}, L.V{1n}}}, L.C{Nu.n176()}}, (h, (hk, (hb, {==}))))
    case Con{_, +r} Pc.Size.small{}:
      L.le([Pc.Cost(x, Pc.Size.small{}, [e], 2n, True{}), Pc.Len(r), w, k, Lo.Block(f, [By.Know.at{2n}], 2n, 6n), v], [L.F{L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.V{0n}, L.B{Nu.n256(), L.V{1n}}}}}, L.P{L.V{2n}, L.C{Nu.n170()}}}, L.F{L.V{3n}, L.C{6n}}, L.F{L.V{4n}, L.C{n93()}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.C{Nu.n35()}, L.P{L.V{3n}, L.P{L.C{0n}, L.P{L.V{4n}, L.V{0n}}}}}, L.B{Nu.n256(), L.V{1n}}}}, L.P{L.P{L.C{Nu.n576()}, L.P{L.V{5n}, L.V{2n}}}, L.C{25n}}, (h, (hk, (hb, {==}))))
    case Con{_, +r} Pc.Size.mid{}:
      L.le([Pc.Cost(x, Pc.Size.mid{}, [e], 3n, True{}), Pc.Len(r), w, k, Lo.Block(f, [By.Know.at{2n}], 2n, 6n), v], [L.F{L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.V{0n}, L.B{Nu.n256(), L.V{1n}}}}}, L.P{L.V{2n}, L.C{Nu.n192()}}}, L.F{L.V{3n}, L.C{6n}}, L.F{L.V{4n}, L.C{n93()}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.C{Nu.n41()}, L.P{L.V{3n}, L.P{L.C{0n}, L.P{L.V{4n}, L.V{0n}}}}}, L.B{Nu.n256(), L.V{1n}}}}, L.P{L.P{L.C{Nu.n576()}, L.P{L.V{5n}, L.V{2n}}}, L.C{76n}}, (h, (hk, (hb, {==}))))
    case Con{_, +r} Pc.Size.large{}:
      L.le([Pc.Cost(x, Pc.Size.large{}, [e], 6n, True{}), Pc.Len(r), w, k, Lo.Block(f, [By.Know.at{2n}], 2n, 6n), v], [L.F{L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.V{0n}, L.B{Nu.n256(), L.V{1n}}}}}, L.P{L.V{2n}, L.C{Nu.n238()}}}, L.F{L.V{3n}, L.C{6n}}, L.F{L.V{4n}, L.C{n93()}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.C{Nu.n57()}, L.P{L.V{3n}, L.P{L.C{0n}, L.P{L.V{4n}, L.V{0n}}}}}, L.B{Nu.n256(), L.V{1n}}}}, L.P{L.P{L.C{Nu.n576()}, L.P{L.V{5n}, L.V{2n}}}, L.C{190n}}, (h, (hk, (hb, {==}))))

def push.list(s: Mask(), z: Pc.Size, +f: Cd.Code, +x: Cd.Code, +e: By.Know, +k: Nat, +late: Bool, +v: Nat, +w: Nat, +hb: {Nat.is_le(Lo.Block(f, [By.Know.at{2n}], 2n, 6n), 95n) == True{} : Bool}, +hk: {Nat.is_le(k, 6n) == True{} : Bool}, h: {Nat.is_le(Nat.add(320n, Nat.add(0n, Nat.add(Pc.Cost(x, z, [e], 1n+Pc.Size.r(z), True{}), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Nil{}, None{}, False{}, s, z))) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.mul(150n, 1n), Nat.add(Pc.Cost(Push(f, x), z, [e], k, late), Pc.Charge(s))), Nat.add(576n, Nat.add(v, w))) == True{} : Bool}:
  match s z:
    case Nil{} Pc.Size.small{}:
      L.le([Pc.Cost(x, Pc.Size.small{}, [e], 2n, True{}), w, k, Lo.Block(f, [By.Know.at{2n}], 2n, 6n), v], [L.F{L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.V{0n}, L.C{0n}}}}, L.P{L.V{1n}, L.C{Nu.n264()}}}, L.F{L.V{2n}, L.C{6n}}, L.F{L.V{3n}, L.C{n93()}}], L.P{L.C{n150()}, L.P{L.P{L.C{Nu.n35()}, L.P{L.V{2n}, L.P{L.C{0n}, L.P{L.V{3n}, L.V{0n}}}}}, L.C{0n}}}, L.P{L.C{Nu.n576()}, L.P{L.V{4n}, L.V{1n}}}, (h, (hk, (hb, {==}))))
    case Nil{} Pc.Size.mid{}:
      L.le([Pc.Cost(x, Pc.Size.mid{}, [e], 3n, True{}), w, k, Lo.Block(f, [By.Know.at{2n}], 2n, 6n), v], [L.F{L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.V{0n}, L.C{0n}}}}, L.P{L.V{1n}, L.C{Nu.n320()}}}, L.F{L.V{2n}, L.C{6n}}, L.F{L.V{3n}, L.C{n93()}}], L.P{L.C{n150()}, L.P{L.P{L.C{Nu.n41()}, L.P{L.V{2n}, L.P{L.C{0n}, L.P{L.V{3n}, L.V{0n}}}}}, L.C{0n}}}, L.P{L.C{Nu.n576()}, L.P{L.V{4n}, L.V{1n}}}, (h, (hk, (hb, {==}))))
    case Nil{} Pc.Size.large{}:
      L.le([Pc.Cost(x, Pc.Size.large{}, [e], 6n, True{}), w, k, Lo.Block(f, [By.Know.at{2n}], 2n, 6n), v], [L.F{L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.V{0n}, L.C{0n}}}}, L.P{L.V{1n}, L.C{Nu.n280()}}}, L.F{L.V{2n}, L.C{6n}}, L.F{L.V{3n}, L.C{n93()}}], L.P{L.C{n150()}, L.P{L.P{L.C{Nu.n57()}, L.P{L.V{2n}, L.P{L.C{0n}, L.P{L.V{3n}, L.V{0n}}}}}, L.C{0n}}}, L.P{L.C{Nu.n576()}, L.P{L.V{4n}, L.V{1n}}}, (h, (hk, (hb, {==}))))
    case Con{_, +r} Pc.Size.small{}:
      L.le([Pc.Cost(x, Pc.Size.small{}, [e], 2n, True{}), Pc.Len(r), w, k, Lo.Block(f, [By.Know.at{2n}], 2n, 6n), v], [L.F{L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.V{0n}, L.B{Nu.n256(), L.V{1n}}}}}, L.P{L.V{2n}, L.C{Nu.n170()}}}, L.F{L.V{3n}, L.C{6n}}, L.F{L.V{4n}, L.C{n93()}}], L.P{L.C{n150()}, L.P{L.P{L.C{Nu.n35()}, L.P{L.V{3n}, L.P{L.C{0n}, L.P{L.V{4n}, L.V{0n}}}}}, L.B{Nu.n256(), L.V{1n}}}}, L.P{L.C{Nu.n576()}, L.P{L.V{5n}, L.V{2n}}}, (h, (hk, (hb, {==}))))
    case Con{_, +r} Pc.Size.mid{}:
      L.le([Pc.Cost(x, Pc.Size.mid{}, [e], 3n, True{}), Pc.Len(r), w, k, Lo.Block(f, [By.Know.at{2n}], 2n, 6n), v], [L.F{L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.V{0n}, L.B{Nu.n256(), L.V{1n}}}}}, L.P{L.V{2n}, L.C{Nu.n192()}}}, L.F{L.V{3n}, L.C{6n}}, L.F{L.V{4n}, L.C{n93()}}], L.P{L.C{n150()}, L.P{L.P{L.C{Nu.n41()}, L.P{L.V{3n}, L.P{L.C{0n}, L.P{L.V{4n}, L.V{0n}}}}}, L.B{Nu.n256(), L.V{1n}}}}, L.P{L.C{Nu.n576()}, L.P{L.V{5n}, L.V{2n}}}, (h, (hk, (hb, {==}))))
    case Con{_, +r} Pc.Size.large{}:
      L.le([Pc.Cost(x, Pc.Size.large{}, [e], 6n, True{}), Pc.Len(r), w, k, Lo.Block(f, [By.Know.at{2n}], 2n, 6n), v], [L.F{L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.V{0n}, L.B{Nu.n256(), L.V{1n}}}}}, L.P{L.V{2n}, L.C{Nu.n238()}}}, L.F{L.V{3n}, L.C{6n}}, L.F{L.V{4n}, L.C{n93()}}], L.P{L.C{n150()}, L.P{L.P{L.C{Nu.n57()}, L.P{L.V{3n}, L.P{L.C{0n}, L.P{L.V{4n}, L.V{0n}}}}}, L.B{Nu.n256(), L.V{1n}}}}, L.P{L.C{Nu.n576()}, L.P{L.V{5n}, L.V{2n}}}, (h, (hk, (hb, {==}))))

# More arguments
# --------------
#
# The code af makes the list of the arguments of f. A frame of the size t below it puts the
# value of x in front.

# the frame f below them makes the call
def more.sum(a: Mask(), b: Mask(), z: Pc.Size, +f: Cd.Code, +c: Cd.Code, +e: By.Know, +k: Nat, +late: Bool, +t: Nat, +n: Nat, +v: Nat, +w: Nat, h: {Nat.is_le(Nat.add(Nat.add(Nat.mul(150n, 1n+n), Pc.Charge(b)), Pc.Cost(c, z, [e], 1n+Pc.Size.r(z), True{})), Nat.add(Tw.Made(z, a, b, 1n+Pc.Size.r(z), t), v)) == True{} : Bool}, +hk: {Nat.is_le(k, 6n) == True{} : Bool},
  +hb: {Nat.is_le(Lo.Block(f, [By.Know.at{2n}], 2n, 6n), Nat.add(43n, Nat.mul(150n, 1n+n))) == True{} : Bool}, own: {Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(a)), t), Nat.add(w, Nat.add(Nat.add(96n, 84n), Pc.Bare(a, 264n, 170n)))) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(320n, Nat.add(Pc.Cost(Push(f, c), z, [e], k, late), Pc.Charge(Nv.Mask.or(b, a)))), Nat.add(Nat.add(576n, Nat.add(v, w)), Pc.Low.pot(False{}, Nv.Mask.or(b, a), z))) == True{} : Bool}:
  match a b z:
    case Nil{} Nil{} Pc.Size.small{}:
      L.le([n, Pc.Cost(c, Pc.Size.small{}, [e], 2n, True{}), t, v, k, w, Lo.Block(f, [By.Know.at{2n}], 2n, 6n)], [L.F{L.P{L.P{L.M{n150(), L.P{L.C{1n}, L.V{0n}}}, L.C{0n}}, L.V{1n}}, L.P{L.P{L.C{0n}, L.P{L.C{Nu.n37()}, L.V{2n}}}, L.V{3n}}}, L.F{L.V{4n}, L.C{6n}}, L.F{L.P{L.C{Nu.n320()}, L.V{2n}}, L.P{L.V{5n}, L.C{n444()}}}, L.F{L.V{6n}, L.P{L.C{43n}, L.M{n150(), L.P{L.C{1n}, L.V{0n}}}}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.C{Nu.n35()}, L.P{L.V{4n}, L.P{L.C{0n}, L.P{L.V{6n}, L.V{1n}}}}}, L.C{0n}}}, L.P{L.P{L.C{Nu.n576()}, L.P{L.V{3n}, L.V{5n}}}, L.C{Nu.n160()}}, (h, (hk, (own, (hb, {==})))))
    case Nil{} Nil{} Pc.Size.mid{}:
      L.le([n, Pc.Cost(c, Pc.Size.mid{}, [e], 3n, True{}), t, v, k, w, Lo.Block(f, [By.Know.at{2n}], 2n, 6n)], [L.F{L.P{L.P{L.M{n150(), L.P{L.C{1n}, L.V{0n}}}, L.C{0n}}, L.V{1n}}, L.P{L.P{L.C{0n}, L.P{L.C{Nu.n44()}, L.V{2n}}}, L.V{3n}}}, L.F{L.V{4n}, L.C{6n}}, L.F{L.P{L.C{Nu.n320()}, L.V{2n}}, L.P{L.V{5n}, L.C{n444()}}}, L.F{L.V{6n}, L.P{L.C{43n}, L.M{n150(), L.P{L.C{1n}, L.V{0n}}}}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.C{Nu.n41()}, L.P{L.V{4n}, L.P{L.C{0n}, L.P{L.V{6n}, L.V{1n}}}}}, L.C{0n}}}, L.P{L.P{L.C{Nu.n576()}, L.P{L.V{3n}, L.V{5n}}}, L.C{Nu.n164()}}, (h, (hk, (own, (hb, {==})))))
    case Nil{} Nil{} Pc.Size.large{}:
      L.le([n, Pc.Cost(c, Pc.Size.large{}, [e], 6n, True{}), t, v, k, w, Lo.Block(f, [By.Know.at{2n}], 2n, 6n)], [L.F{L.P{L.P{L.M{n150(), L.P{L.C{1n}, L.V{0n}}}, L.C{0n}}, L.V{1n}}, L.P{L.P{L.C{0n}, L.P{L.C{Nu.n63()}, L.V{2n}}}, L.V{3n}}}, L.F{L.V{4n}, L.C{6n}}, L.F{L.P{L.C{Nu.n320()}, L.V{2n}}, L.P{L.V{5n}, L.C{n444()}}}, L.F{L.V{6n}, L.P{L.C{43n}, L.M{n150(), L.P{L.C{1n}, L.V{0n}}}}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.C{Nu.n57()}, L.P{L.V{4n}, L.P{L.C{0n}, L.P{L.V{6n}, L.V{1n}}}}}, L.C{0n}}}, L.P{L.P{L.C{Nu.n576()}, L.P{L.V{3n}, L.V{5n}}}, L.C{Nu.n176()}}, (h, (hk, (own, (hb, {==})))))
    case Nil{} Con{_, +x2} Pc.Size.small{}:
      L.le([n, Pc.Len(x2), Pc.Cost(c, Pc.Size.small{}, [e], 2n, True{}), t, v, k, w, Lo.Block(f, [By.Know.at{2n}], 2n, 6n)], [L.F{L.P{L.P{L.M{n150(), L.P{L.C{1n}, L.V{0n}}}, L.B{Nu.n256(), L.V{1n}}}, L.V{2n}}, L.P{L.P{L.C{0n}, L.P{L.C{Nu.n37()}, L.V{3n}}}, L.V{4n}}}, L.F{L.V{5n}, L.C{6n}}, L.F{L.P{L.C{Nu.n320()}, L.V{3n}}, L.P{L.V{6n}, L.C{n444()}}}, L.F{L.V{7n}, L.P{L.C{43n}, L.M{n150(), L.P{L.C{1n}, L.V{0n}}}}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.C{Nu.n35()}, L.P{L.V{5n}, L.P{L.C{0n}, L.P{L.V{7n}, L.V{2n}}}}}, L.B{Nu.n256(), L.V{1n}}}}, L.P{L.P{L.C{Nu.n576()}, L.P{L.V{4n}, L.V{6n}}}, L.C{25n}}, (h, (hk, (own, (hb, {==})))))
    case Nil{} Con{_, +x2} Pc.Size.mid{}:
      L.le([n, Pc.Len(x2), Pc.Cost(c, Pc.Size.mid{}, [e], 3n, True{}), t, v, k, w, Lo.Block(f, [By.Know.at{2n}], 2n, 6n)], [L.F{L.P{L.P{L.M{n150(), L.P{L.C{1n}, L.V{0n}}}, L.B{Nu.n256(), L.V{1n}}}, L.V{2n}}, L.P{L.P{L.C{0n}, L.P{L.C{Nu.n44()}, L.V{3n}}}, L.V{4n}}}, L.F{L.V{5n}, L.C{6n}}, L.F{L.P{L.C{Nu.n320()}, L.V{3n}}, L.P{L.V{6n}, L.C{n444()}}}, L.F{L.V{7n}, L.P{L.C{43n}, L.M{n150(), L.P{L.C{1n}, L.V{0n}}}}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.C{Nu.n41()}, L.P{L.V{5n}, L.P{L.C{0n}, L.P{L.V{7n}, L.V{2n}}}}}, L.B{Nu.n256(), L.V{1n}}}}, L.P{L.P{L.C{Nu.n576()}, L.P{L.V{4n}, L.V{6n}}}, L.C{76n}}, (h, (hk, (own, (hb, {==})))))
    case Nil{} Con{_, +x2} Pc.Size.large{}:
      L.le([n, Pc.Len(x2), Pc.Cost(c, Pc.Size.large{}, [e], 6n, True{}), t, v, k, w, Lo.Block(f, [By.Know.at{2n}], 2n, 6n)], [L.F{L.P{L.P{L.M{n150(), L.P{L.C{1n}, L.V{0n}}}, L.B{Nu.n256(), L.V{1n}}}, L.V{2n}}, L.P{L.P{L.C{0n}, L.P{L.C{Nu.n63()}, L.V{3n}}}, L.V{4n}}}, L.F{L.V{5n}, L.C{6n}}, L.F{L.P{L.C{Nu.n320()}, L.V{3n}}, L.P{L.V{6n}, L.C{n444()}}}, L.F{L.V{7n}, L.P{L.C{43n}, L.M{n150(), L.P{L.C{1n}, L.V{0n}}}}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.C{Nu.n57()}, L.P{L.V{5n}, L.P{L.C{0n}, L.P{L.V{7n}, L.V{2n}}}}}, L.B{Nu.n256(), L.V{1n}}}}, L.P{L.P{L.C{Nu.n576()}, L.P{L.V{4n}, L.V{6n}}}, L.C{190n}}, (h, (hk, (own, (hb, {==})))))
    case Con{_, +x1} Nil{} Pc.Size.small{}:
      L.le([n, Pc.Cost(c, Pc.Size.small{}, [e], 2n, True{}), t, v, k, Pc.Len(x1), w, Lo.Block(f, [By.Know.at{2n}], 2n, 6n)], [L.F{L.P{L.P{L.M{n150(), L.P{L.C{1n}, L.V{0n}}}, L.C{0n}}, L.V{1n}}, L.P{L.P{L.C{0n}, L.P{L.C{n51()}, L.V{2n}}}, L.V{3n}}}, L.F{L.V{4n}, L.C{6n}}, L.F{L.P{L.P{L.C{Nu.n320()}, L.B{Nu.n256(), L.V{5n}}}, L.V{2n}}, L.P{L.V{6n}, L.C{n350()}}}, L.F{L.V{7n}, L.P{L.C{43n}, L.M{n150(), L.P{L.C{1n}, L.V{0n}}}}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.C{Nu.n35()}, L.P{L.V{4n}, L.P{L.C{0n}, L.P{L.V{7n}, L.V{1n}}}}}, L.B{Nu.n256(), L.V{5n}}}}, L.P{L.P{L.C{Nu.n576()}, L.P{L.V{3n}, L.V{6n}}}, L.C{25n}}, (h, (hk, (own, (hb, {==})))))
    case Con{_, +x1} Nil{} Pc.Size.mid{}:
      L.le([n, Pc.Cost(c, Pc.Size.mid{}, [e], 3n, True{}), t, v, k, Pc.Len(x1), w, Lo.Block(f, [By.Know.at{2n}], 2n, 6n)], [L.F{L.P{L.P{L.M{n150(), L.P{L.C{1n}, L.V{0n}}}, L.C{0n}}, L.V{1n}}, L.P{L.P{L.C{0n}, L.P{L.C{n60()}, L.V{2n}}}, L.V{3n}}}, L.F{L.V{4n}, L.C{6n}}, L.F{L.P{L.P{L.C{Nu.n320()}, L.B{Nu.n256(), L.V{5n}}}, L.V{2n}}, L.P{L.V{6n}, L.C{n350()}}}, L.F{L.V{7n}, L.P{L.C{43n}, L.M{n150(), L.P{L.C{1n}, L.V{0n}}}}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.C{Nu.n41()}, L.P{L.V{4n}, L.P{L.C{0n}, L.P{L.V{7n}, L.V{1n}}}}}, L.B{Nu.n256(), L.V{5n}}}}, L.P{L.P{L.C{Nu.n576()}, L.P{L.V{3n}, L.V{6n}}}, L.C{76n}}, (h, (hk, (own, (hb, {==})))))
    case Con{_, +x1} Nil{} Pc.Size.large{}:
      L.le([n, Pc.Cost(c, Pc.Size.large{}, [e], 6n, True{}), t, v, k, Pc.Len(x1), w, Lo.Block(f, [By.Know.at{2n}], 2n, 6n)], [L.F{L.P{L.P{L.M{n150(), L.P{L.C{1n}, L.V{0n}}}, L.C{0n}}, L.V{1n}}, L.P{L.P{L.C{0n}, L.P{L.C{n84()}, L.V{2n}}}, L.V{3n}}}, L.F{L.V{4n}, L.C{6n}}, L.F{L.P{L.P{L.C{Nu.n320()}, L.B{Nu.n256(), L.V{5n}}}, L.V{2n}}, L.P{L.V{6n}, L.C{n350()}}}, L.F{L.V{7n}, L.P{L.C{43n}, L.M{n150(), L.P{L.C{1n}, L.V{0n}}}}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.C{Nu.n57()}, L.P{L.V{4n}, L.P{L.C{0n}, L.P{L.V{7n}, L.V{1n}}}}}, L.B{Nu.n256(), L.V{5n}}}}, L.P{L.P{L.C{Nu.n576()}, L.P{L.V{3n}, L.V{6n}}}, L.C{190n}}, (h, (hk, (own, (hb, {==})))))
    case Con{_, +x1} Con{_, +x2} Pc.Size.small{}:
      L.le([n, Pc.Len(x2), Pc.Cost(c, Pc.Size.small{}, [e], 2n, True{}), Nat.min(Pc.Len(x1), Pc.Len(x2)), Nat.min(Pc.Len(x2), Pc.Len(x1)), t, v, k, Pc.Len(x1), w, Lo.Block(f, [By.Know.at{2n}], 2n, 6n), Pc.Len(Nv.Mask.or(x2, x1))], [L.F{L.P{L.P{L.M{n150(), L.P{L.C{1n}, L.V{0n}}}, L.B{Nu.n256(), L.V{1n}}}, L.V{2n}}, L.P{L.P{L.P{L.P{L.C{58n}, L.M{Nu.n128(), L.V{3n}}}, L.P{L.C{58n}, L.M{Nu.n128(), L.V{4n}}}}, L.P{L.C{n51()}, L.V{5n}}}, L.V{6n}}}, L.F{L.V{7n}, L.C{6n}}, L.F{L.P{L.P{L.C{Nu.n320()}, L.B{Nu.n256(), L.V{8n}}}, L.V{5n}}, L.P{L.V{9n}, L.C{n350()}}}, L.F{L.V{10n}, L.P{L.C{43n}, L.M{n150(), L.P{L.C{1n}, L.V{0n}}}}}, L.W{Nu.n128(), L.P{L.V{11n}, L.V{3n}}, L.P{L.V{8n}, L.V{1n}}}, L.W{Nu.n128(), L.P{L.V{11n}, L.V{4n}}, L.P{L.V{8n}, L.V{1n}}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.C{Nu.n35()}, L.P{L.V{7n}, L.P{L.C{0n}, L.P{L.V{10n}, L.V{2n}}}}}, L.B{Nu.n256(), L.V{11n}}}}, L.P{L.P{L.C{Nu.n576()}, L.P{L.V{6n}, L.V{9n}}}, L.C{25n}}, (h, (hk, (own, (hb, (Tw.or.len(x1, x2), (Tw.len.or(x1, x2), {==})))))))
    case Con{_, +x1} Con{_, +x2} Pc.Size.mid{}:
      L.le([n, Pc.Len(x2), Pc.Cost(c, Pc.Size.mid{}, [e], 3n, True{}), Nat.min(Pc.Len(x1), Pc.Len(x2)), Nat.min(Pc.Len(x2), Pc.Len(x1)), t, v, k, Pc.Len(x1), w, Lo.Block(f, [By.Know.at{2n}], 2n, 6n), Pc.Len(Nv.Mask.or(x2, x1))], [L.F{L.P{L.P{L.M{n150(), L.P{L.C{1n}, L.V{0n}}}, L.B{Nu.n256(), L.V{1n}}}, L.V{2n}}, L.P{L.P{L.P{L.P{L.C{67n}, L.M{Nu.n128(), L.V{3n}}}, L.P{L.C{67n}, L.M{Nu.n128(), L.V{4n}}}}, L.P{L.C{n60()}, L.V{5n}}}, L.V{6n}}}, L.F{L.V{7n}, L.C{6n}}, L.F{L.P{L.P{L.C{Nu.n320()}, L.B{Nu.n256(), L.V{8n}}}, L.V{5n}}, L.P{L.V{9n}, L.C{n350()}}}, L.F{L.V{10n}, L.P{L.C{43n}, L.M{n150(), L.P{L.C{1n}, L.V{0n}}}}}, L.W{Nu.n128(), L.P{L.V{11n}, L.V{3n}}, L.P{L.V{8n}, L.V{1n}}}, L.W{Nu.n128(), L.P{L.V{11n}, L.V{4n}}, L.P{L.V{8n}, L.V{1n}}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.C{Nu.n41()}, L.P{L.V{7n}, L.P{L.C{0n}, L.P{L.V{10n}, L.V{2n}}}}}, L.B{Nu.n256(), L.V{11n}}}}, L.P{L.P{L.C{Nu.n576()}, L.P{L.V{6n}, L.V{9n}}}, L.C{76n}}, (h, (hk, (own, (hb, (Tw.or.len(x1, x2), (Tw.len.or(x1, x2), {==})))))))
    case Con{_, +x1} Con{_, +x2} Pc.Size.large{}:
      L.le([n, Pc.Len(x2), Pc.Cost(c, Pc.Size.large{}, [e], 6n, True{}), Nat.min(Pc.Len(x1), Pc.Len(x2)), Nat.min(Pc.Len(x2), Pc.Len(x1)), t, v, k, Pc.Len(x1), w, Lo.Block(f, [By.Know.at{2n}], 2n, 6n), Pc.Len(Nv.Mask.or(x2, x1))], [L.F{L.P{L.P{L.M{n150(), L.P{L.C{1n}, L.V{0n}}}, L.B{Nu.n256(), L.V{1n}}}, L.V{2n}}, L.P{L.P{L.P{L.P{L.C{93n}, L.M{Nu.n128(), L.V{3n}}}, L.P{L.C{93n}, L.M{Nu.n128(), L.V{4n}}}}, L.P{L.C{n84()}, L.V{5n}}}, L.V{6n}}}, L.F{L.V{7n}, L.C{6n}}, L.F{L.P{L.P{L.C{Nu.n320()}, L.B{Nu.n256(), L.V{8n}}}, L.V{5n}}, L.P{L.V{9n}, L.C{n350()}}}, L.F{L.V{10n}, L.P{L.C{43n}, L.M{n150(), L.P{L.C{1n}, L.V{0n}}}}}, L.W{Nu.n128(), L.P{L.V{11n}, L.V{3n}}, L.P{L.V{8n}, L.V{1n}}}, L.W{Nu.n128(), L.P{L.V{11n}, L.V{4n}}, L.P{L.V{8n}, L.V{1n}}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.C{Nu.n57()}, L.P{L.V{7n}, L.P{L.C{0n}, L.P{L.V{10n}, L.V{2n}}}}}, L.B{Nu.n256(), L.V{11n}}}}, L.P{L.P{L.C{Nu.n576()}, L.P{L.V{6n}, L.V{9n}}}, L.C{190n}}, (h, (hk, (own, (hb, (Tw.or.len(x1, x2), (Tw.len.or(x1, x2), {==})))))))

# as the list of the arguments of the next call
def next.sum(a: Mask(), b: Mask(), z: Pc.Size, +c: Cd.Code, +e: By.Know, +k: Nat, +late: Bool, +t: Nat, +n: Nat, +v: Nat, +w: Nat, h: {Nat.is_le(Nat.add(Nat.add(Nat.mul(150n, 1n+n), Pc.Charge(b)), Pc.Cost(c, z, [e], k, late)), Nat.add(Tw.Made(z, a, b, k, t), v)) == True{} : Bool}, +hk: {Nat.is_le(k, 6n) == True{} : Bool}, own: {Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(a)), t), Nat.add(w, Nat.add(Nat.add(96n, 84n), Pc.Bare(a, 264n, 170n)))) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.mul(150n, 1n+(1n+n)), Nat.add(Pc.Cost(c, z, [e], k, late), Pc.Charge(Nv.Mask.or(b, a)))), Nat.add(576n, Nat.add(v, w))) == True{} : Bool}:
  match a b z:
    case Nil{} Nil{} Pc.Size.small{}:
      L.le([n, Pc.Cost(c, Pc.Size.small{}, [e], k, late), k, t, v, w], [L.F{L.P{L.P{L.M{n150(), L.P{L.C{1n}, L.V{0n}}}, L.C{0n}}, L.V{1n}}, L.P{L.P{L.C{0n}, L.P{L.P{L.C{Nu.n35()}, L.V{2n}}, L.V{3n}}}, L.V{4n}}}, L.F{L.V{2n}, L.C{6n}}, L.F{L.P{L.C{Nu.n320()}, L.V{3n}}, L.P{L.V{5n}, L.C{n444()}}}], L.P{L.M{n150(), L.P{L.C{1n}, L.P{L.C{1n}, L.V{0n}}}}, L.P{L.V{1n}, L.C{0n}}}, L.P{L.C{Nu.n576()}, L.P{L.V{4n}, L.V{5n}}}, (h, (hk, (own, {==}))))
    case Nil{} Nil{} Pc.Size.mid{}:
      L.le([n, Pc.Cost(c, Pc.Size.mid{}, [e], k, late), k, t, v, w], [L.F{L.P{L.P{L.M{n150(), L.P{L.C{1n}, L.V{0n}}}, L.C{0n}}, L.V{1n}}, L.P{L.P{L.C{0n}, L.P{L.P{L.C{Nu.n41()}, L.V{2n}}, L.V{3n}}}, L.V{4n}}}, L.F{L.V{2n}, L.C{6n}}, L.F{L.P{L.C{Nu.n320()}, L.V{3n}}, L.P{L.V{5n}, L.C{n444()}}}], L.P{L.M{n150(), L.P{L.C{1n}, L.P{L.C{1n}, L.V{0n}}}}, L.P{L.V{1n}, L.C{0n}}}, L.P{L.C{Nu.n576()}, L.P{L.V{4n}, L.V{5n}}}, (h, (hk, (own, {==}))))
    case Nil{} Nil{} Pc.Size.large{}:
      L.le([n, Pc.Cost(c, Pc.Size.large{}, [e], k, late), k, t, v, w], [L.F{L.P{L.P{L.M{n150(), L.P{L.C{1n}, L.V{0n}}}, L.C{0n}}, L.V{1n}}, L.P{L.P{L.C{0n}, L.P{L.P{L.C{Nu.n57()}, L.V{2n}}, L.V{3n}}}, L.V{4n}}}, L.F{L.V{2n}, L.C{6n}}, L.F{L.P{L.C{Nu.n320()}, L.V{3n}}, L.P{L.V{5n}, L.C{n444()}}}], L.P{L.M{n150(), L.P{L.C{1n}, L.P{L.C{1n}, L.V{0n}}}}, L.P{L.V{1n}, L.C{0n}}}, L.P{L.C{Nu.n576()}, L.P{L.V{4n}, L.V{5n}}}, (h, (hk, (own, {==}))))
    case Nil{} Con{_, +x2} Pc.Size.small{}:
      L.le([n, Pc.Len(x2), Pc.Cost(c, Pc.Size.small{}, [e], k, late), k, t, v, w], [L.F{L.P{L.P{L.M{n150(), L.P{L.C{1n}, L.V{0n}}}, L.B{Nu.n256(), L.V{1n}}}, L.V{2n}}, L.P{L.P{L.C{0n}, L.P{L.P{L.C{Nu.n35()}, L.V{3n}}, L.V{4n}}}, L.V{5n}}}, L.F{L.V{3n}, L.C{6n}}, L.F{L.P{L.C{Nu.n320()}, L.V{4n}}, L.P{L.V{6n}, L.C{n444()}}}], L.P{L.M{n150(), L.P{L.C{1n}, L.P{L.C{1n}, L.V{0n}}}}, L.P{L.V{2n}, L.B{Nu.n256(), L.V{1n}}}}, L.P{L.C{Nu.n576()}, L.P{L.V{5n}, L.V{6n}}}, (h, (hk, (own, {==}))))
    case Nil{} Con{_, +x2} Pc.Size.mid{}:
      L.le([n, Pc.Len(x2), Pc.Cost(c, Pc.Size.mid{}, [e], k, late), k, t, v, w], [L.F{L.P{L.P{L.M{n150(), L.P{L.C{1n}, L.V{0n}}}, L.B{Nu.n256(), L.V{1n}}}, L.V{2n}}, L.P{L.P{L.C{0n}, L.P{L.P{L.C{Nu.n41()}, L.V{3n}}, L.V{4n}}}, L.V{5n}}}, L.F{L.V{3n}, L.C{6n}}, L.F{L.P{L.C{Nu.n320()}, L.V{4n}}, L.P{L.V{6n}, L.C{n444()}}}], L.P{L.M{n150(), L.P{L.C{1n}, L.P{L.C{1n}, L.V{0n}}}}, L.P{L.V{2n}, L.B{Nu.n256(), L.V{1n}}}}, L.P{L.C{Nu.n576()}, L.P{L.V{5n}, L.V{6n}}}, (h, (hk, (own, {==}))))
    case Nil{} Con{_, +x2} Pc.Size.large{}:
      L.le([n, Pc.Len(x2), Pc.Cost(c, Pc.Size.large{}, [e], k, late), k, t, v, w], [L.F{L.P{L.P{L.M{n150(), L.P{L.C{1n}, L.V{0n}}}, L.B{Nu.n256(), L.V{1n}}}, L.V{2n}}, L.P{L.P{L.C{0n}, L.P{L.P{L.C{Nu.n57()}, L.V{3n}}, L.V{4n}}}, L.V{5n}}}, L.F{L.V{3n}, L.C{6n}}, L.F{L.P{L.C{Nu.n320()}, L.V{4n}}, L.P{L.V{6n}, L.C{n444()}}}], L.P{L.M{n150(), L.P{L.C{1n}, L.P{L.C{1n}, L.V{0n}}}}, L.P{L.V{2n}, L.B{Nu.n256(), L.V{1n}}}}, L.P{L.C{Nu.n576()}, L.P{L.V{5n}, L.V{6n}}}, (h, (hk, (own, {==}))))
    case Con{_, +x1} Nil{} Pc.Size.small{}:
      L.le([n, Pc.Cost(c, Pc.Size.small{}, [e], k, late), k, t, v, Pc.Len(x1), w], [L.F{L.P{L.P{L.M{n150(), L.P{L.C{1n}, L.V{0n}}}, L.C{0n}}, L.V{1n}}, L.P{L.P{L.C{0n}, L.P{L.P{L.C{Nu.n49()}, L.V{2n}}, L.V{3n}}}, L.V{4n}}}, L.F{L.V{2n}, L.C{6n}}, L.F{L.P{L.P{L.C{Nu.n320()}, L.B{Nu.n256(), L.V{5n}}}, L.V{3n}}, L.P{L.V{6n}, L.C{n350()}}}], L.P{L.M{n150(), L.P{L.C{1n}, L.P{L.C{1n}, L.V{0n}}}}, L.P{L.V{1n}, L.B{Nu.n256(), L.V{5n}}}}, L.P{L.C{Nu.n576()}, L.P{L.V{4n}, L.V{6n}}}, (h, (hk, (own, {==}))))
    case Con{_, +x1} Nil{} Pc.Size.mid{}:
      L.le([n, Pc.Cost(c, Pc.Size.mid{}, [e], k, late), k, t, v, Pc.Len(x1), w], [L.F{L.P{L.P{L.M{n150(), L.P{L.C{1n}, L.V{0n}}}, L.C{0n}}, L.V{1n}}, L.P{L.P{L.C{0n}, L.P{L.P{L.C{Nu.n57()}, L.V{2n}}, L.V{3n}}}, L.V{4n}}}, L.F{L.V{2n}, L.C{6n}}, L.F{L.P{L.P{L.C{Nu.n320()}, L.B{Nu.n256(), L.V{5n}}}, L.V{3n}}, L.P{L.V{6n}, L.C{n350()}}}], L.P{L.M{n150(), L.P{L.C{1n}, L.P{L.C{1n}, L.V{0n}}}}, L.P{L.V{1n}, L.B{Nu.n256(), L.V{5n}}}}, L.P{L.C{Nu.n576()}, L.P{L.V{4n}, L.V{6n}}}, (h, (hk, (own, {==}))))
    case Con{_, +x1} Nil{} Pc.Size.large{}:
      L.le([n, Pc.Cost(c, Pc.Size.large{}, [e], k, late), k, t, v, Pc.Len(x1), w], [L.F{L.P{L.P{L.M{n150(), L.P{L.C{1n}, L.V{0n}}}, L.C{0n}}, L.V{1n}}, L.P{L.P{L.C{0n}, L.P{L.P{L.C{Nu.n78()}, L.V{2n}}, L.V{3n}}}, L.V{4n}}}, L.F{L.V{2n}, L.C{6n}}, L.F{L.P{L.P{L.C{Nu.n320()}, L.B{Nu.n256(), L.V{5n}}}, L.V{3n}}, L.P{L.V{6n}, L.C{n350()}}}], L.P{L.M{n150(), L.P{L.C{1n}, L.P{L.C{1n}, L.V{0n}}}}, L.P{L.V{1n}, L.B{Nu.n256(), L.V{5n}}}}, L.P{L.C{Nu.n576()}, L.P{L.V{4n}, L.V{6n}}}, (h, (hk, (own, {==}))))
    case Con{_, +x1} Con{_, +x2} Pc.Size.small{}:
      L.le([n, Pc.Len(x2), Pc.Cost(c, Pc.Size.small{}, [e], k, late), Nat.min(Pc.Len(x1), Pc.Len(x2)), Nat.min(Pc.Len(x2), Pc.Len(x1)), k, t, v, Pc.Len(x1), w, Pc.Len(Nv.Mask.or(x2, x1))], [L.F{L.P{L.P{L.M{n150(), L.P{L.C{1n}, L.V{0n}}}, L.B{Nu.n256(), L.V{1n}}}, L.V{2n}}, L.P{L.P{L.P{L.P{L.C{58n}, L.M{Nu.n128(), L.V{3n}}}, L.P{L.C{58n}, L.M{Nu.n128(), L.V{4n}}}}, L.P{L.P{L.C{Nu.n49()}, L.V{5n}}, L.V{6n}}}, L.V{7n}}}, L.F{L.V{5n}, L.C{6n}}, L.F{L.P{L.P{L.C{Nu.n320()}, L.B{Nu.n256(), L.V{8n}}}, L.V{6n}}, L.P{L.V{9n}, L.C{n350()}}}, L.W{Nu.n128(), L.P{L.V{10n}, L.V{3n}}, L.P{L.V{8n}, L.V{1n}}}, L.W{Nu.n128(), L.P{L.V{10n}, L.V{4n}}, L.P{L.V{8n}, L.V{1n}}}], L.P{L.M{n150(), L.P{L.C{1n}, L.P{L.C{1n}, L.V{0n}}}}, L.P{L.V{2n}, L.B{Nu.n256(), L.V{10n}}}}, L.P{L.C{Nu.n576()}, L.P{L.V{7n}, L.V{9n}}}, (h, (hk, (own, (Tw.or.len(x1, x2), (Tw.len.or(x1, x2), {==}))))))
    case Con{_, +x1} Con{_, +x2} Pc.Size.mid{}:
      L.le([n, Pc.Len(x2), Pc.Cost(c, Pc.Size.mid{}, [e], k, late), Nat.min(Pc.Len(x1), Pc.Len(x2)), Nat.min(Pc.Len(x2), Pc.Len(x1)), k, t, v, Pc.Len(x1), w, Pc.Len(Nv.Mask.or(x2, x1))], [L.F{L.P{L.P{L.M{n150(), L.P{L.C{1n}, L.V{0n}}}, L.B{Nu.n256(), L.V{1n}}}, L.V{2n}}, L.P{L.P{L.P{L.P{L.C{67n}, L.M{Nu.n128(), L.V{3n}}}, L.P{L.C{67n}, L.M{Nu.n128(), L.V{4n}}}}, L.P{L.P{L.C{Nu.n57()}, L.V{5n}}, L.V{6n}}}, L.V{7n}}}, L.F{L.V{5n}, L.C{6n}}, L.F{L.P{L.P{L.C{Nu.n320()}, L.B{Nu.n256(), L.V{8n}}}, L.V{6n}}, L.P{L.V{9n}, L.C{n350()}}}, L.W{Nu.n128(), L.P{L.V{10n}, L.V{3n}}, L.P{L.V{8n}, L.V{1n}}}, L.W{Nu.n128(), L.P{L.V{10n}, L.V{4n}}, L.P{L.V{8n}, L.V{1n}}}], L.P{L.M{n150(), L.P{L.C{1n}, L.P{L.C{1n}, L.V{0n}}}}, L.P{L.V{2n}, L.B{Nu.n256(), L.V{10n}}}}, L.P{L.C{Nu.n576()}, L.P{L.V{7n}, L.V{9n}}}, (h, (hk, (own, (Tw.or.len(x1, x2), (Tw.len.or(x1, x2), {==}))))))
    case Con{_, +x1} Con{_, +x2} Pc.Size.large{}:
      L.le([n, Pc.Len(x2), Pc.Cost(c, Pc.Size.large{}, [e], k, late), Nat.min(Pc.Len(x1), Pc.Len(x2)), Nat.min(Pc.Len(x2), Pc.Len(x1)), k, t, v, Pc.Len(x1), w, Pc.Len(Nv.Mask.or(x2, x1))], [L.F{L.P{L.P{L.M{n150(), L.P{L.C{1n}, L.V{0n}}}, L.B{Nu.n256(), L.V{1n}}}, L.V{2n}}, L.P{L.P{L.P{L.P{L.C{93n}, L.M{Nu.n128(), L.V{3n}}}, L.P{L.C{93n}, L.M{Nu.n128(), L.V{4n}}}}, L.P{L.P{L.C{Nu.n78()}, L.V{5n}}, L.V{6n}}}, L.V{7n}}}, L.F{L.V{5n}, L.C{6n}}, L.F{L.P{L.P{L.C{Nu.n320()}, L.B{Nu.n256(), L.V{8n}}}, L.V{6n}}, L.P{L.V{9n}, L.C{n350()}}}, L.W{Nu.n128(), L.P{L.V{10n}, L.V{3n}}, L.P{L.V{8n}, L.V{1n}}}, L.W{Nu.n128(), L.P{L.V{10n}, L.V{4n}}, L.P{L.V{8n}, L.V{1n}}}], L.P{L.M{n150(), L.P{L.C{1n}, L.P{L.C{1n}, L.V{0n}}}}, L.P{L.V{2n}, L.B{Nu.n256(), L.V{10n}}}}, L.P{L.C{Nu.n576()}, L.P{L.V{7n}, L.V{9n}}}, (h, (hk, (own, (Tw.or.len(x1, x2), (Tw.len.or(x1, x2), {==}))))))

# The laws
# --------

def Next(+c: Cd.Code) -> Cd.Code:
  Nv.Code.then(Nv.Spine.next(), c)

def kept.le(+n: Nat, +x: Nat, +c: Nat, +m: Nat, h: {Nat.is_le(Nat.add(n, Nat.add(x, c)), m) == True{} : Bool}) -> {Nat.is_le(Nat.add(Nat.add(n, c), x), m) == True{} : Bool}:
  L.le([n, x, c, m], [L.F{L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.V{3n}}], L.P{L.P{L.V{0n}, L.V{2n}}, L.V{1n}}, L.V{3n}, (h, {==}))

def app.block(dead: Bool) -> {Nat.is_le(Lo.Block(Cd.Code.app{dead, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, [By.Know.at{6n}, By.Know.at{2n}], 2n, 6n), 88n) == True{} : Bool}:
  match dead:
    case False{}:
      {==}
    case True{}:
      {==}

def runs.call(raw: Bool, +z: Pc.Size, +s: Mask(), +c: Cd.Code, +a: Cd.Code, +p: Nv.Spine, +w: Nat, lows: Lo.Lows(s, c, w)) -> Pc.Low(raw, s, Pc.Out.of(raw, Nv.Out.call(s, c, a, p)), w, z):
  match raw:
    case False{}:
      Lo.runs(False{}, z, s, c, w, lows)
    case True{}:
      Lo.runs(True{}, z, s, c, w, lows)

# the list of the argument of f
def args.at(+z: Pc.Size, +nm: Name(), +e0: Bool, +rest: Mask(), +r: Nat, +sf: Mask(), +af: Cd.Code, +sx: Mask(), +f: Cd.Code, +v: Nat, +e: By.Know, +k: Nat, +late: Bool, list: Pc.Listed(Nv.Spine.of{nm, Con{e0, rest}, 1n+r}, sf, af, v, z), he: Pc.Is.env(Nv.Mask.or(sf, sx), e, z)) ->
  {Nat.is_le(Nat.add(Nat.add(Nat.mul(150n, 1n+Pc.Len(rest)), Pc.Charge(sf)), Pc.Cost(Nv.Code.wait(sx, sf, f, af), z, [e], k, late)), Nat.add(Tw.Made(z, sx, sf, k, Tw.Top(sx, f)), v)) == True{} : Bool}:
  +q = Nat.mul(150n, 1n+Pc.Len(rest))
  Tw.core(z, sx, sf, f, af, e, k, late, Nat.add(q, Pc.Charge(sf)), v, Tw.env.swap(sx, sf, e, z, he),
    +x => +l => i => kept.le(q, Pc.Cost(af, z, [x], 1n+Pc.Size.r(z), l), Pc.Charge(sf), v, K.p2.snd(Pc.Ok(True{}), {Nat.is_le(Nat.add(q, Nat.add(Pc.Cost(af, z, [x], 1n+Pc.Size.r(z), l), Pc.Charge(sf))), v) == True{} : Bool}, list({==}, x, 1n+Pc.Size.r(z), l, i, Tw.state.rest(l, z)))))

def plain.low(+z: Pc.Size, +dead: Bool, +raw: Bool, +sf: Mask(), +cf: Cd.Code, +sx: Mask(), +c: Cd.Code, +v: Nat, +w: Nat, fun: Pc.Claims(Nil{}, None{}, False{}, 0n, sf, cf, v), val: Pc.Claims(Nil{}, None{}, False{}, 0n, sx, c, w)) ->
  Pc.Low(raw, Nv.Mask.or(sf, sx), Pc.Out.of(raw, Nv.Out.run(Nv.Mask.or(sf, sx), Nv.Code.wait(sx, sf, Nv.Code.then(Cd.Code.app{dead, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, c), cf))), Nat.add(576n, Nat.add(v, w)), z):
  +h = {Cd.Code.app{dead, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}} : Cd.Code}
  +f = Nv.Code.then(h, c)
  Lo.runs(raw, z, Nv.Mask.or(sf, sx), Nv.Code.wait(sx, sf, f, cf), Nat.add(576n, Nat.add(v, w)), Tw.lows.two(sx, sf, f, cf, v, w, 184n, 576n, Tw.then.own(sx, h, c, w, 88n, val, app.block(dead)), {==}, fun))

def one.at(+z: Pc.Size, +nm: Name(), +dead: Bool, +sx: Mask(), +c: Cd.Code, +v: Nat, +w: Nat, val: Pc.Claim(Nil{}, None{}, False{}, 0n, sx, c, w, z)) -> Pc.Low(False{}, sx, Push(Named(nm, dead), c), Nat.add(576n, Nat.add(v, w)), z):
  +e => +k => +late => he => hk => push.low(sx, z, Named(nm, dead), c, e, k, late, v, w, named.block(nm, dead), Lo.state.le(k, late, z, hk), val(e, By.Know.nil{}, By.Know.nil{}, 1n+Pc.Size.r(z), True{}, (he, Tw.state.rest(True{}, z))))

def one.lows(+nm: Name(), +dead: Bool, +sx: Mask(), +c: Cd.Code, +v: Nat, +w: Nat, val: Pc.Claims(Nil{}, None{}, False{}, 0n, sx, c, w)) -> Lo.Lows(sx, Push(Named(nm, dead), c), Nat.add(576n, Nat.add(v, w))):
  (g1, g2) = val
  (g3, g4) = g2
  (one.at(Pc.Size.small{}, nm, dead, sx, c, v, w, g1), (one.at(Pc.Size.mid{}, nm, dead, sx, c, v, w, g3), one.at(Pc.Size.large{}, nm, dead, sx, c, v, w, g4)))

def more.at(+z: Pc.Size, +nm: Name(), +dead: Bool, +e0: Bool, +rest: Mask(), +r: Nat, +sf: Mask(), +af: Cd.Code, +sx: Mask(), +c: Cd.Code, +v: Nat, +w: Nat, list: Pc.Listed(Nv.Spine.of{nm, Con{e0, rest}, 1n+r}, sf, af, v, z),
  +own: {Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(sx)), Tw.Top(sx, Next(c))), Nat.add(w, Nat.add(Nat.add(96n, 84n), Pc.Bare(sx, 264n, 170n)))) == True{} : Bool}) ->
  Pc.Low(False{}, Nv.Mask.or(sf, sx), Push(Call(nm, dead, e0, rest), Nv.Code.wait(sx, sf, Next(c), af)), Nat.add(576n, Nat.add(v, w)), z):
  +e => +k => +late => he => hk => more.sum(sx, sf, z, Call(nm, dead, e0, rest), Nv.Code.wait(sx, sf, Next(c), af), e, k, late, Tw.Top(sx, Next(c)), Pc.Len(rest), v, w,
    args.at(z, nm, e0, rest, r, sf, af, sx, Next(c), v, e, 1n+Pc.Size.r(z), True{}, list, he), Lo.state.le(k, late, z, hk), call.block(nm, dead, e0, rest), own)

def more.lows(+nm: Name(), +dead: Bool, +e0: Bool, +rest: Mask(), +r: Nat, +sf: Mask(), +cf: Cd.Code, +rf: Cd.Code, +af: Cd.Code, +sx: Mask(), +c: Cd.Code, +v: Nat, +w: Nat, list: Ws.Lists(Nv.Out{sf, cf, rf, af, Nv.Spine.of{nm, Con{e0, rest}, 1n+r}}, v),
  +own: {Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(sx)), Tw.Top(sx, Next(c))), Nat.add(w, Nat.add(Nat.add(96n, 84n), Pc.Bare(sx, 264n, 170n)))) == True{} : Bool}) ->
  Lo.Lows(Nv.Mask.or(sf, sx), Push(Call(nm, dead, e0, rest), Nv.Code.wait(sx, sf, Next(c), af)), Nat.add(576n, Nat.add(v, w))):
  (g1, g2) = list
  (g3, g4) = g2
  (more.at(Pc.Size.small{}, nm, dead, e0, rest, r, sf, af, sx, c, v, w, g1, own), (more.at(Pc.Size.mid{}, nm, dead, e0, rest, r, sf, af, sx, c, v, w, g3, own), more.at(Pc.Size.large{}, nm, dead, e0, rest, r, sf, af, sx, c, v, w, g4, own)))

def next.own(+sx: Mask(), +c: Cd.Code, +w: Nat, val: Pc.Claims(Nil{}, None{}, False{}, 0n, sx, c, w)) -> {Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(sx)), Tw.Top(sx, Next(c))), Nat.add(w, Nat.add(Nat.add(96n, 84n), Pc.Bare(sx, 264n, 170n)))) == True{} : Bool}:
  Tw.then.own(sx, Nv.Spine.next(), c, w, 84n, val, {==})

# a call that has no argument yet needs nothing
def bare.free(+nm: Name(), +r: Nat, +sf: Mask(), +cf: Cd.Code, +rf: Cd.Code, +af: Cd.Code, +v: Nat, list: Ws.Lists(Nv.Out{sf, cf, rf, af, Nv.Spine.of{nm, Nil{}, 1n+r}}, v)) -> {sf == Nil{} : Mask()}:
  (g, _) = list
  K.p2.fst({sf == Nil{} : Mask()}, {Nat.is_le(Nat.add(Nat.mul(150n, 0n), Nat.add(Pc.Cost(af, Pc.Size.small{}, [By.Know.nil{}], 0n, False{}), Pc.Charge(sf))), v) == True{} : Bool}, g({==}, By.Know.nil{}, 0n, False{}, Lo.env.nil(sf, Pc.Size.small{}), {==}))

def run.by(p: Nv.Spine, +z: Pc.Size, +dead: Bool, +raw: Bool, +sf: Mask(), +cf: Cd.Code, +rf: Cd.Code, +af: Cd.Code, +sx: Mask(), +c: Cd.Code, +v: Nat, +w: Nat, fun: Pc.Claims(Nil{}, None{}, False{}, 0n, sf, cf, v), list: Ws.Lists(Nv.Out{sf, cf, rf, af, p}, v), val: Pc.Claims(Nil{}, None{}, False{}, 0n, sx, c, w)) ->
  Pc.Low(raw, Pc.Out.needs(Nv.Call.run.out(dead, p, sf, cf, af, sx, c)), Pc.Out.of(raw, Nv.Call.run.out(dead, p, sf, cf, af, sx, c)), Nat.add(576n, Nat.add(v, w)), z):
  match p:
    case Nv.Spine.none{}:
      plain.low(z, dead, raw, sf, cf, sx, c, v, w, fun, val)
    case Nv.Spine.of{_, _, 0n}:
      plain.low(z, dead, raw, sf, cf, sx, c, v, w, fun, val)
    case Nv.Spine.of{+nm, Nil{}, 1n+(+r)}:
      %Equal.sym(Mask(), sf, Nil{}, bare.free(nm, r, sf, cf, rf, af, v, list)) :
        Pc.Low(raw, Pc.Out.needs(Nv.Call.run.out(dead, Nv.Spine.of{nm, Nil{}, 1n+r}, _, cf, af, sx, c)), Pc.Out.of(raw, Nv.Call.run.out(dead, Nv.Spine.of{nm, Nil{}, 1n+r}, _, cf, af, sx, c)), Nat.add(576n, Nat.add(v, w)), z)
      runs.call(raw, z, sx, Push(Named(nm, dead), c), Push(Nv.Spine.first(), c), Nv.Spine.of{nm, Con{dead, Nil{}}, r}, Nat.add(576n, Nat.add(v, w)), one.lows(nm, dead, sx, c, v, w, val))
    case Nv.Spine.of{+nm, Con{+e0, +rest}, 1n+(+r)}:
      +a = Nv.Code.wait(sx, sf, Next(c), af)
      runs.call(raw, z, Nv.Mask.or(sf, sx), Push(Call(nm, dead, e0, rest), a), a, Nv.Spine.of{nm, Con{dead, Con{e0, rest}}, r}, Nat.add(576n, Nat.add(v, w)), more.lows(nm, dead, e0, rest, r, sf, cf, rf, af, sx, c, v, w, list, next.own(sx, c, w, val)))

def Ws.run(z, dead, raw, f, x, v, w, fun, list, val):
  match dead f x:
    case False{} Nv.Out{+sf, +cf, +rf, +af, +p} Nv.Out{+sx, +cx, _, _, _}:
      run.by(p, z, False{}, raw, sf, cf, rf, af, sx, cx, v, w, fun, list, val)
    case True{} Nv.Out{+sf, +cf, +rf, +af, +p} Nv.Out{+sx, _, +rx, _, _}:
      run.by(p, z, True{}, raw, sf, cf, rf, af, sx, rx, v, w, fun, list, val)

# one more in the list
def one.list(+z: Pc.Size, +nm: Name(), +r: Nat, +dead: Bool, +sx: Mask(), +c: Cd.Code, +v: Nat, +w: Nat, val: Pc.Claim(Nil{}, None{}, False{}, 0n, sx, c, w, z)) -> Pc.Listed(Nv.Spine.of{nm, Con{dead, Nil{}}, r}, sx, Push(Nv.Spine.first(), c), Nat.add(576n, Nat.add(v, w)), z):
  _ => +e => +k => +late => he => hk => ({==}, push.list(sx, z, Nv.Spine.first(), c, e, k, late, v, w, {==}, Lo.state.le(k, late, z, hk), val(e, By.Know.nil{}, By.Know.nil{}, 1n+Pc.Size.r(z), True{}, (he, Tw.state.rest(True{}, z)))))

def more.list(+z: Pc.Size, +nm: Name(), +dead: Bool, +e0: Bool, +rest: Mask(), +r: Nat, +sf: Mask(), +af: Cd.Code, +sx: Mask(), +c: Cd.Code, +v: Nat, +w: Nat, list: Pc.Listed(Nv.Spine.of{nm, Con{e0, rest}, 1n+r}, sf, af, v, z),
  +own: {Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(sx)), Tw.Top(sx, Next(c))), Nat.add(w, Nat.add(Nat.add(96n, 84n), Pc.Bare(sx, 264n, 170n)))) == True{} : Bool}) ->
  Pc.Listed(Nv.Spine.of{nm, Con{dead, Con{e0, rest}}, r}, Nv.Mask.or(sf, sx), Nv.Code.wait(sx, sf, Next(c), af), Nat.add(576n, Nat.add(v, w)), z):
  _ => +e => +k => +late => he => hk => ({==}, next.sum(sx, sf, z, Nv.Code.wait(sx, sf, Next(c), af), e, k, late, Tw.Top(sx, Next(c)), Pc.Len(rest), v, w,
    args.at(z, nm, e0, rest, r, sf, af, sx, Next(c), v, e, k, late, list, he), Lo.state.le(k, late, z, hk), own))

# the claim for one size out of three
def three(z: Pc.Size, -P: Pc.Size -> Type, a: P(Pc.Size.small{}), b: P(Pc.Size.mid{}), c: P(Pc.Size.large{})) -> P(z):
  match z:
    case Pc.Size.small{}:
      a
    case Pc.Size.mid{}:
      b
    case Pc.Size.large{}:
      c

def pick.claim(z: Pc.Size, -s: Mask(), -c: Cd.Code, -w: Nat, val: Pc.Claims(Nil{}, None{}, False{}, 0n, s, c, w)) -> Pc.Claim(Nil{}, None{}, False{}, 0n, s, c, w, z):
  (g1, g2) = val
  (g3, g4) = g2
  three(z, y => Pc.Claim(Nil{}, None{}, False{}, 0n, s, c, w, y), g1, g3, g4)

def pick.list(z: Pc.Size, -f: Nv.Out, -w: Nat, list: Ws.Lists(f, w)) -> Pc.Listed(Pc.Out.spine(f), Pc.Out.needs(f), Pc.Out.args(f), w, z):
  (g1, g2) = list
  (g3, g4) = g2
  three(z, y => Pc.Listed(Pc.Out.spine(f), Pc.Out.needs(f), Pc.Out.args(f), w, y), g1, g3, g4)

# a term that is no call has no list
def none.list(+s: Mask(), +a: Cd.Code, +w: Nat, +z: Pc.Size) -> Pc.Listed(Nv.Spine.none{}, s, a, w, z):
  no => K.ff(@+e: By.Know -> @+k: Nat -> @+late: Bool -> Pc.Is.env(s, e, z) -> Pc.State(k, late, z) -> K.P2(Pc.Ok(True{}), {Nat.is_le(Nat.add(0n, Nat.add(Pc.Cost(a, z, [e], k, late), Pc.Charge(s))), w) == True{} : Bool}), no)

def list.by(p: Nv.Spine, +z: Pc.Size, +dead: Bool, +sf: Mask(), +cf: Cd.Code, +rf: Cd.Code, +af: Cd.Code, +sx: Mask(), +c: Cd.Code, +v: Nat, +w: Nat, list: Ws.Lists(Nv.Out{sf, cf, rf, af, p}, v), val: Pc.Claims(Nil{}, None{}, False{}, 0n, sx, c, w)) ->
  Pc.Listed(Pc.Out.spine(Nv.Call.run.out(dead, p, sf, cf, af, sx, c)), Pc.Out.needs(Nv.Call.run.out(dead, p, sf, cf, af, sx, c)), Pc.Out.args(Nv.Call.run.out(dead, p, sf, cf, af, sx, c)), Nat.add(576n, Nat.add(v, w)), z):
  match p:
    case Nv.Spine.none{}:
      none.list(Nv.Mask.or(sf, sx), Cd.Code.stuck{}, Nat.add(576n, Nat.add(v, w)), z)
    case Nv.Spine.of{_, _, 0n}:
      none.list(Nv.Mask.or(sf, sx), Cd.Code.stuck{}, Nat.add(576n, Nat.add(v, w)), z)
    case Nv.Spine.of{+nm, Nil{}, 1n+(+r)}:
      %Equal.sym(Mask(), sf, Nil{}, bare.free(nm, r, sf, cf, rf, af, v, list)) :
        Pc.Listed(Nv.Spine.of{nm, Con{dead, Nil{}}, r}, Nv.Mask.or(_, sx), Push(Nv.Spine.first(), c), Nat.add(576n, Nat.add(v, w)), z)
      one.list(z, nm, r, dead, sx, c, v, w, pick.claim(z, sx, c, w, val))
    case Nv.Spine.of{+nm, Con{+e0, +rest}, 1n+(+r)}:
      more.list(z, nm, dead, e0, rest, r, sf, af, sx, c, v, w, pick.list(z, Nv.Out{sf, cf, rf, af, Nv.Spine.of{nm, Con{e0, rest}, 1n+r}}, v, list), next.own(sx, c, w, val))

def Ws.run_list(z, dead, f, x, v, w, list, val):
  match dead f x:
    case False{} Nv.Out{+sf, +cf, +rf, +af, +p} Nv.Out{+sx, +cx, _, _, _}:
      list.by(p, z, False{}, sf, cf, rf, af, sx, cx, v, w, list, val)
    case True{} Nv.Out{+sf, +cf, +rf, +af, +p} Nv.Out{+sx, _, +rx, _, _}:
      list.by(p, z, True{}, sf, cf, rf, af, sx, rx, v, w, list, val)
