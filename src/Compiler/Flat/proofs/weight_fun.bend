# flat: a function as a value, and in the case tree of a def
# =========================================================
#
# The code of a function finds its argument in the pending list. As a value it is a cell with
# this code; in the case tree it runs when an argument waits, else the def waits for one.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Code/proofs/view.bend as Cv
import ../../Naive/impl.bend as Nv
import ../../../Shared/proofs/lin.bend as Li
import ./bytes.bend as By
import ./weight_place.bend as Pc
import ./weight_kit.bend as Kt
import ../../../Shared/proofs/nums.bend as Nu

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# As a value
# ----------

# the pending list that the code of a function makes from its argument
def Near() -> By.Know:
  By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}}

# with this list the code may cost less than with any
def Near.pot(s: List<&2, Bool>, +z: Pc.Size) -> Nat:
  Pc.Bare(s, Pc.Size.pick(z, Nu.n148(), Nu.n260(), Nu.n322()), Pc.Size.pick(z, 12n, Nu.n124(), Nu.n322()))

def Near.cost(+c: Cd.Code, y: By.Know, +z: Pc.Size) -> Nat:
  Pc.Cost(c, z, [y, Near(), By.Know.nil{}], 2n, False{})

def Body(+s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +z: Pc.Size) -> Type:
  @+y: By.Know -> Pc.Is.env(s, y, z) -> {Nat.is_le(Nat.add(Nu.n320(), Nat.add(Near.cost(c, y, z), Pc.Charge(s))), Nat.add(w, Near.pot(s, z))) == True{} : Bool}

def Bodies(+s: List<&2, Bool>, +c: Cd.Code, +w: Nat) -> Type:
  Sigma<&1, &1, Body(s, c, w, Pc.Size.small{}), _ => Sigma<&1, &1, Body(s, c, w, Pc.Size.mid{}), _ => Body(s, c, w, Pc.Size.large{})>>

# the block of a function is no larger than its three forms
def block.le(c: Cd.Code, +dead: Bool, +env: List<&2, By.Know>, +nw: Nat, +k: Nat, +x: Nat, +y: Nat, +z: Nat) -> {Nat.is_le(By.Block.cost(Nv.Fun.code(dead, c), env, nw, k, x, y, z), By.Fun.cost(nw, x, y, z)) == True{} : Bool}:
  +a = Nat.add(Nu.n42(), Nat.add(Nat.mul(2n, nw), x))
  +b = Nat.max(Nat.sub(Nat.add(Nu.n47(), Nat.add(Nat.mul(2n, nw), y)), Nu.n123()), Nat.sub(Nat.add(Nu.n61(), Nat.add(Nat.mul(2n, nw), z)), Nu.n5000()))
  Cv.code.at.f(Nu.n23(), Nat, c, u => By.Block.cost(Nv.Fun.code(dead, u), env, nw, k, x, y, z),
    _ => By.Fun.cost(nw, x, y, z), _ => r => Le(r, By.Fun.cost(nw, x, y, z)),
    _ => K.le.refl(By.Fun.cost(nw, x, y, z)), {==},
    K.le.trans(13n, a, Nat.max(a, b), {==}, Kt.max.l(a, b)))

def Value(+dead: Bool, +c: Cd.Code) -> Cd.Code:
  Cd.Code.clo{dead, Nv.Fun.code(dead, c), [Nv.Atom.e()], Cd.Code.ret{Cd.Atom.loc{1n}}}

# One bound for all three forms
# -----------------------------
#
# Before the block runs, the cost of a closure consists of allocation,
# loading the environment, saving the continuation and returning. These
# charges plus the largest net cost of any of the three forms must fit
# the budget. Empty and held environments need different budgets.

def Peak(s: List<&2, Bool>) -> Nat:
  Pc.Bare(s, Nu.n226(), Nu.n90())

# The three net costs are 42 + 36, 47 + 41 - 123 and 61 + 56 - 400
# plus the potential reserved for that form.
def peak.ok(+s: List<&2, Bool>, z: Pc.Size) ->
  Le(Nat.add(Pc.Size.pick(z, Nu.n42(), Nu.n47(), Nu.n61()), Nat.add(Pc.Size.pick(z, Nu.n36(), Nu.n41(), Nu.n56()), Near.pot(s, z))),
     Nat.add(Pc.Size.pick(z, 0n, Nu.n123(), Nu.n400()), Peak(s))):
  match s z:
    case Nil{} Pc.Size.small{}: {==}
    case Nil{} Pc.Size.mid{}: {==}
    case Nil{} Pc.Size.large{}: {==}
    case Con{_, _} Pc.Size.small{}: {==}
    case Con{_, _} Pc.Size.mid{}: {==}
    case Con{_, _} Pc.Size.large{}: {==}

def setup.bound(+alloc: Nat, +load: Nat, +v: Nat, +vmax: Nat, +save: Nat, +k: Nat, +limit: Nat, +ret: Nat, +charge: Nat, +peak: Nat, +budget: Nat,
    env: Le(v, vmax),
    state: Le(k, limit),
    fits: Le(Nat.add(Nu.n16(), Nat.add(alloc, Nat.add(load, Nat.add(vmax, Nat.add(save, Nat.add(Nat.mul(2n, limit), Nat.add(ret, peak))))))), budget)) ->
  Le(Nat.add(Nat.add(Nu.n328(), Nat.add(alloc, Nat.add(load, Nat.add(v, Nat.add(save, Nat.add(Nat.mul(2n, k), Nat.add(ret, charge))))))), Nat.add(8n, peak)), Nat.add(Nu.n320(), Nat.add(charge, budget))):
  Li.lin([alloc, load, v, vmax, save, k, limit, ret, charge, peak, budget],
    [Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}},
     Li.Hy{2n, Li.Ex.v{5n}, Li.Ex.v{6n}},
     Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n16()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{6n}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{9n}}}}}}}}, Li.Ex.v{10n}}],
    Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n328()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{8n}}}}}}}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{9n}}},
    Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{10n}}},
    {==}, (env, (state, (fits, {==}))))

def form.bound(+q: Nat, +charge: Nat, +peak: Nat, +budget: Nat, +nw: Nat, +x: Nat, +w: Nat, +pot: Nat, +price: Nat, +entry: Nat, +rebate: Nat,
    setup: Le(Nat.add(q, Nat.add(8n, peak)), Nat.add(Nu.n320(), Nat.add(charge, budget))),
    words: Le(Nat.mul(2n, nw), 8n),
    body: Le(Nat.add(Nu.n320(), Nat.add(x, charge)), Nat.add(w, pot)),
    fits: Le(Nat.add(price, Nat.add(entry, pot)), Nat.add(rebate, peak))) ->
  Le(Nat.add(q, Nat.add(price, Nat.add(Nat.mul(2n, nw), Nat.add(entry, x)))), Nat.add(rebate, Nat.add(w, budget))):
  Li.lin([q, charge, peak, budget, nw, x, w, pot, price, entry, rebate],
    [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}},
     Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.k{8n}},
     Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}},
     Li.Hy{1n, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.v{7n}}}, Li.Ex.add{Li.Ex.v{10n}, Li.Ex.v{2n}}}],
    Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.v{5n}}}}},
    Li.Ex.add{Li.Ex.v{10n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{3n}}},
    {==}, (setup, (words, (body, (fits, {==})))))

def block.bound(+alloc: Nat, +load: Nat, +v: Nat, +save: Nat, +k: Nat, +ret: Nat, +charge: Nat, +b: Nat, +f: Nat, +w: Nat, +budget: Nat,
    fun: Le(Nat.add(Nat.add(Nu.n328(), Nat.add(alloc, Nat.add(load, Nat.add(v, Nat.add(save, Nat.add(Nat.mul(2n, k), Nat.add(ret, charge))))))), f), Nat.add(w, budget)),
    block: Le(b, f)) ->
  Le(Nat.add(Nu.n320(), Nat.add(0n, Nat.add(Nat.add(Nat.add(alloc, Nat.add(load, Nat.add(v, 0n))), Nat.add(b, Nat.add(8n, Nat.add(save, Nat.add(Nat.mul(2n, k), ret))))), charge))), Nat.add(w, budget)):
  Li.lin([alloc, load, v, save, k, ret, charge, b, f, w, budget],
    [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n328()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}}}}}, Li.Ex.v{8n}}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.v{10n}}},
     Li.Hy{1n, Li.Ex.v{7n}, Li.Ex.v{8n}}],
    Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{5n}}}}}}, Li.Ex.v{6n}}}},
    Li.Ex.add{Li.Ex.v{9n}, Li.Ex.v{10n}},
    {==}, (fun, (block, {==})))

# Keep the code of the block and its three possible charges together.
def Near.block(+dead: Bool, +c: Cd.Code, +y: By.Know) -> Nat:
  By.Block.cost(Nv.Fun.code(dead, c), [y, By.Know.at{2n}], By.Fun.words(dead), 2n,
    36n+Near.cost(c, y, Pc.Size.small{}), 41n+Near.cost(c, y, Pc.Size.mid{}), 56n+Near.cost(c, y, Pc.Size.large{}))

def value.bound(+s: List<&2, Bool>, +dead: Bool, +c: Cd.Code, +w: Nat, +k: Nat, +y: By.Know,
    +alloc: Nat, +load: Nat, +v: Nat, +vmax: Nat, +save: Nat, +limit: Nat, +ret: Nat, +budget: Nat,
    near: Bodies(s, c, w), env: Le(v, vmax), state: Le(k, limit),
    small: Pc.Is.env(s, y, Pc.Size.small{}), mid: Pc.Is.env(s, y, Pc.Size.mid{}), large: Pc.Is.env(s, y, Pc.Size.large{}),
    fits: Le(Nat.add(Nu.n16(), Nat.add(alloc, Nat.add(load, Nat.add(vmax, Nat.add(save, Nat.add(Nat.mul(2n, limit), Nat.add(ret, Peak(s)))))))), budget)) ->
  Le(Nat.add(Nu.n320(), Nat.add(0n, Nat.add(Nat.add(Nat.add(alloc, Nat.add(load, Nat.add(v, 0n))), Nat.add(Near.block(dead, c, y), Nat.add(8n, Nat.add(save, Nat.add(Nat.mul(2n, k), ret))))), Pc.Charge(s)))), Nat.add(w, budget)):
  (n1, n2) = near
  (n3, n4) = n2
  +x1 = Near.cost(c, y, Pc.Size.small{})
  +x2 = Near.cost(c, y, Pc.Size.mid{})
  +x3 = Near.cost(c, y, Pc.Size.large{})
  +nw = By.Fun.words(dead)
  +b = Near.block(dead, c, y)
  +f = By.Fun.cost(nw, 36n+x1, 41n+x2, 56n+x3)
  +charge = Pc.Charge(s)
  +q = Nat.add(Nu.n328(), Nat.add(alloc, Nat.add(load, Nat.add(v, Nat.add(save, Nat.add(Nat.mul(2n, k), Nat.add(ret, charge)))))))
  +setup = setup.bound(alloc, load, v, vmax, save, k, limit, ret, charge, Peak(s), budget, env, state, fits)
  +hf = Kt.with.near(q, nw, 36n+x1, 41n+x2, 56n+x3, Nat.add(w, budget),
    form.bound(q, charge, Peak(s), budget, nw, x1, w, Near.pot(s, Pc.Size.small{}), Nu.n42(), Nu.n36(), 0n,
      setup, Kt.words.le(dead), n1(y, small), peak.ok(s, Pc.Size.small{})),
    form.bound(q, charge, Peak(s), budget, nw, x2, w, Near.pot(s, Pc.Size.mid{}), Nu.n47(), Nu.n41(), Nu.n123(),
      setup, Kt.words.le(dead), n3(y, mid), peak.ok(s, Pc.Size.mid{})),
    form.bound(q, charge, Peak(s), budget, nw, x3, w, Near.pot(s, Pc.Size.large{}), Nu.n61(), Nu.n56(), Nu.n400(),
      setup, Kt.words.le(dead), n4(y, large), peak.ok(s, Pc.Size.large{})))
  block.bound(alloc, load, v, save, k, ret, charge, b, f, w, budget,
    hf, block.le(c, dead, [y, By.Know.at{2n}], nw, 2n, 36n+x1, 41n+x2, 56n+x3))

# State bounds the continuation, with a tighter limit when the heap
# pointer still has to be written back.
def Limit(late: Bool, z: Pc.Size) -> Nat:
  match late:
    case False{}: 6n
    case True{}: 1n+Pc.Size.r(z)

def state.limit(late: Bool, +k: Nat, +z: Pc.Size, st: Pc.State(k, late, z)) -> Le(k, Limit(late, z)):
  match late:
    case False{}: st
    case True{}: st

# Without an environment the function has no cell and returns a constant.
def nil.fits(s: List<&2, Bool>, z: Pc.Size, late: Bool) ->
  Le(Nat.add(Nu.n16(), Nat.add(By.Late(late, Pc.Size.r(z), Pc.Size.o(z)),
    Nat.add(Nat.mul(2n, Limit(late, z)), Nat.add(8n, Peak(s))))), Pc.Pot(Nil{}, None{}, False{}, s, z)):
  match s z late:
    case Nil{} Pc.Size.small{} False{}: {==}
    case Nil{} Pc.Size.small{} True{}: {==}
    case Nil{} Pc.Size.mid{} False{}: {==}
    case Nil{} Pc.Size.mid{} True{}: {==}
    case Nil{} Pc.Size.large{} False{}: {==}
    case Nil{} Pc.Size.large{} True{}: {==}
    case Con{_, _} Pc.Size.small{} False{}: {==}
    case Con{_, _} Pc.Size.small{} True{}: {==}
    case Con{_, _} Pc.Size.mid{} False{}: {==}
    case Con{_, _} Pc.Size.mid{} True{}: {==}
    case Con{_, _} Pc.Size.large{} False{}: {==}
    case Con{_, _} Pc.Size.large{} True{}: {==}

def nil.env(s: List<&2, Bool>, z: Pc.Size) -> Pc.Is.env(s, By.Know.nil{}, z):
  match s:
    case Nil{}: {==}
    case Con{_, _}: {==}

def value.nil(s: List<&2, Bool>, z: Pc.Size, late: Bool, +dead: Bool, +c: Cd.Code, +w: Nat, +k: Nat, near: Bodies(s, c, w), st0: Pc.State(k, late, z)) ->
  {Nat.is_le(Nat.add(Nu.n320(), Nat.add(0n, Nat.add(Pc.Cost(Value(dead, c), z, [By.Know.nil{}], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Nil{}, None{}, False{}, s, z))) == True{} : Bool}:
  +s0 = s
  +z0 = z
  +late0 = late
  value.bound(s0, dead, c, w, k, By.Know.nil{}, 0n, 0n, 0n, 0n,
    By.Late(late0, Pc.Size.r(z0), Pc.Size.o(z0)), Limit(late0, z0), 8n, Pc.Pot(Nil{}, None{}, False{}, s0, z0),
    near, {==}, state.limit(late0, k, z0, st0),
    nil.env(s0, Pc.Size.small{}), nil.env(s0, Pc.Size.mid{}), nil.env(s0, Pc.Size.large{}), nil.fits(s0, z0, late0))

# A held environment occupies one field. The byte price of that field
# is at most seven for both a local and a list.
def Cell.alloc(+z: Pc.Size) -> Nat:
  Nat.add(Nu.n23(), Nat.add(Nat.mul(3n, Pc.Size.r(z)), Pc.Size.o(z)))

def Cell.load(+z: Pc.Size) -> Nat:
  Nat.add(4n, Nat.add(Pc.Size.r(z), Pc.Size.o(z)))

def cell.fits(z: Pc.Size, late: Bool, +b: Bool, +s: List<&2, Bool>) ->
  Le(Nat.add(Nu.n16(), Nat.add(Cell.alloc(z), Nat.add(Cell.load(z), Nat.add(7n, Nat.add(By.Late(True{}, Pc.Size.r(z), Pc.Size.o(z)),
     Nat.add(Nat.mul(2n, Limit(late, z)), Nat.add(1n+Pc.Size.r(z), Peak(Con{b, s})))))))),
     Pc.Pot(Nil{}, None{}, False{}, Con{b, s}, z)):
  match z late:
    case Pc.Size.small{} False{}: {==}
    case Pc.Size.small{} True{}: {==}
    case Pc.Size.mid{} False{}: {==}
    case Pc.Size.mid{} True{}: {==}
    case Pc.Size.large{} False{}: {==}
    case Pc.Size.large{} True{}: {==}

def cell.price(z: Pc.Size) -> Le(1n+Pc.Size.r(z), 7n):
  match z:
    case Pc.Size.small{}: {==}
    case Pc.Size.mid{}: {==}
    case Pc.Size.large{}: {==}

def value.held(e: By.Know, z: Pc.Size, late: Bool, +b0: Bool, +s0: List<&2, Bool>, +dead: Bool, +c: Cd.Code, +w: Nat, +k: Nat, near: Bodies(Con{b0, s0}, c, w), env0: Pc.Is.list(e, z), st0: Pc.State(k, late, z)) ->
  {Nat.is_le(Nat.add(Nu.n320(), Nat.add(0n, Nat.add(Pc.Cost(Value(dead, c), z, [e], k, late), Pc.Charge(Con{b0, s0})))), Nat.add(w, Pc.Pot(Nil{}, None{}, False{}, Con{b0, s0}, z))) == True{} : Bool}:
  match e z late:
    case By.Know.at{+v} +z0 +late0:
      value.bound(Con{b0, s0}, dead, c, w, k, By.Know.at{6n}, Cell.alloc(z0), Cell.load(z0), v, 7n,
        By.Late(True{}, Pc.Size.r(z0), Pc.Size.o(z0)), Limit(late0, z0), 1n+Pc.Size.r(z0), Pc.Pot(Nil{}, None{}, False{}, Con{b0, s0}, z0),
        near, env0, state.limit(late0, k, z0, st0), {==}, {==}, {==}, cell.fits(z0, late0, b0, s0))
    case By.Know.list{_, _} +z0 +late0:
      value.bound(Con{b0, s0}, dead, c, w, k, By.Know.at{6n}, Cell.alloc(z0), Cell.load(z0), 1n+Pc.Size.r(z0), 7n,
        By.Late(True{}, Pc.Size.r(z0), Pc.Size.o(z0)), Limit(late0, z0), 1n+Pc.Size.r(z0), Pc.Pot(Nil{}, None{}, False{}, Con{b0, s0}, z0),
        near, cell.price(z0), state.limit(late0, k, z0, st0), {==}, {==}, {==}, cell.fits(z0, late0, b0, s0))
    case By.Know.nil{} +z0 +late0:
      value.nil(Con{b0, s0}, z0, late0, dead, c, w, k, near, st0)
    case By.Know.lab{} +z0 +late0:
      K.ff({Nat.is_le(Nat.add(Nu.n320(), Nat.add(0n, Nat.add(Pc.Cost(Value(dead, c), z0, [By.Know.lab{}], k, late0), Pc.Charge(Con{b0, s0})))), Nat.add(w, Pc.Pot(Nil{}, None{}, False{}, Con{b0, s0}, z0))) == True{} : Bool}, env0)
    case By.Know.imm{} +z0 +late0:
      K.ff({Nat.is_le(Nat.add(Nu.n320(), Nat.add(0n, Nat.add(Pc.Cost(Value(dead, c), z0, [By.Know.imm{}], k, late0), Pc.Charge(Con{b0, s0})))), Nat.add(w, Pc.Pot(Nil{}, None{}, False{}, Con{b0, s0}, z0))) == True{} : Bool}, env0)

def value.any(s: List<&2, Bool>, +e: By.Know, +z: Pc.Size, +late: Bool, +dead: Bool, +c: Cd.Code, +w: Nat, +k: Nat, near: Bodies(s, c, w), env: Pc.Is.env(s, e, z), st: Pc.State(k, late, z)) ->
  {Nat.is_le(Nat.add(Nu.n320(), Nat.add(0n, Nat.add(Pc.Cost(Value(dead, c), z, [e], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Nil{}, None{}, False{}, s, z))) == True{} : Bool}:
  match s:
    case Nil{}:
      %Equal.sym(By.Know, e, By.Know.nil{}, env) : {Nat.is_le(Nat.add(Nu.n320(), Nat.add(0n, Nat.add(Pc.Cost(Value(dead, c), z, [_], k, late), 0n))), Nat.add(w, Pc.Pot(Nil{}, None{}, False{}, Nil{}, z))) == True{} : Bool}
      value.nil(Nil{}, z, late, dead, c, w, k, near, st)
    case Con{+b0, +s0}:
      value.held(e, z, late, b0, s0, dead, c, w, k, near, env, st)

def value.at(+s: List<&2, Bool>, +e: By.Know, +z: Pc.Size, +late: Bool, +dead: Bool, +c: Cd.Code, +w: Nat, +k: Nat, near: Bodies(s, c, w), h: K.P2(Pc.Is.env(s, e, z), Pc.State(k, late, z))) ->
  {Nat.is_le(Nat.add(Nu.n320(), Nat.add(0n, Nat.add(Pc.Cost(Value(dead, c), z, [e], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Nil{}, None{}, False{}, s, z))) == True{} : Bool}:
  (env, st) = h
  value.any(s, e, z, late, dead, c, w, k, near, env, st)

# LEMMA: a function as a value
def value(raw: Bool, +z: Pc.Size, +n: Nat, +dead: Bool, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, near: Bodies(s, c, w)) ->
  Pc.Claim(Nil{}, None{}, False{}, n, s, Pc.Out.of(raw, Nv.Fun.out(Nil{}, None{}, dead, s, c)), w, z):
  match raw:
    case False{}:
      +e => +p => +a => +k => +late => h => value.at(s, e, z, late, dead, c, w, k, near, h)
    case True{}:
      +e => +p => +a => +k => +late => h => value.at(s, e, z, late, dead, c, w, k, near, h)

# In the case tree of a def
# -------------------------

def Tree(+k0: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code) -> Cd.Code:
  Cd.Code.more{Nv.Atom.p(), c, Cd.Code.pap{k0, dead, Nv.Atom.all(), Cd.Code.ret{Cd.Atom.loc{3n}}}}

# In a case tree the test of a pending argument can run the body,
# build a partial application, or pay for both arms of a branch.
def Pap.cost(+z: Pc.Size, arg: Nat, k: Nat) -> Nat:
  Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Pc.Size.r(z)), Nat.mul(2n, Pc.Size.o(z)))),
    Nat.add(arg, Nat.add(8n, Nat.add(By.Late(True{}, Pc.Size.r(z), Pc.Size.o(z)),
      Nat.add(Nat.mul(2n, k), 1n+Pc.Size.r(z))))))

def Tree.extra(z: Pc.Size, path: Bool) -> Nat:
  Nat.add(13n, Nat.add(7n, Pap.cost(z, Pc.A.most(path), 6n)))

def tree.fits(z: Pc.Size, path: Bool, +key: List<&2, Word(8n)>, +s: List<&2, Bool>) ->
  Le(Nat.add(Pc.Pot([Nv.Pend.arg{False{}}], Some{key}, path, s, z), Tree.extra(z, path)),
     Pc.Pot(Nil{}, Some{key}, path, s, z)):
  match z path:
    case Pc.Size.small{} False{}: {==}
    case Pc.Size.small{} True{}: {==}
    case Pc.Size.mid{} False{}: {==}
    case Pc.Size.mid{} True{}: {==}
    case Pc.Size.large{} False{}: {==}
    case Pc.Size.large{} True{}: {==}

def pap.bound(+price: Nat, +arg: Nat, +limit: Nat, +save: Nat, +k: Nat, +ret: Nat,
    ha: Le(arg, limit),
    hk: Le(k, 6n)) ->
  Le(Nat.add(price, Nat.add(arg, Nat.add(8n, Nat.add(save, Nat.add(Nat.mul(2n, k), ret))))), Nat.add(price, Nat.add(limit, Nat.add(8n, Nat.add(save, Nat.add(Nat.mul(2n, 6n), ret)))))):
  Li.lin([price, arg, limit, save, k, ret],
    [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}},
     Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}],
    Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{5n}}}}}},
    Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.v{5n}}}}}},
    {==}, (ha, (hk, {==})))

def more.bound(+v: Nat, +body: Nat, +pap: Nat, +high: Nat,
    hp: Le(v, 7n),
    bound: Le(pap, high)) ->
  Le(Nat.add(13n, Nat.add(v, Nat.add(body, pap))), Nat.add(body, Nat.add(13n, Nat.add(7n, high)))):
  Li.lin([v, body, pap, high],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{7n}},
     Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}],
    Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}},
    Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.v{3n}}}},
    {==}, (hp, (bound, {==})))

def tree.price(p: By.Know, +z: Pc.Size, +path: Bool, +body: Nat, +arg: Nat, +k: Nat,
    hp: Pc.Is.list(p, z), bound: Le(Pap.cost(z, arg, k), Pap.cost(z, Pc.A.most(path), 6n))) ->
  Le(By.More.cost(p, Pc.Size.r(z), body, Pap.cost(z, arg, k)), Nat.add(body, Tree.extra(z, path))):
  match p:
    case By.Know.at{v}:
      more.bound(v, body, Pap.cost(z, arg, k), Pap.cost(z, Pc.A.most(path), 6n), hp, bound)
    case By.Know.list{_, _}:
      K.le.add(body, Tree.extra(z, path))
    case By.Know.nil{}:
      K.le.trans(Pap.cost(z, arg, k), Pap.cost(z, Pc.A.most(path), 6n), Nat.add(body, Tree.extra(z, path)),
        bound, K.le.trans(Pap.cost(z, Pc.A.most(path), 6n), Tree.extra(z, path), Nat.add(body, Tree.extra(z, path)),
          K.le.right(Nu.n20(), Pap.cost(z, Pc.A.most(path), 6n)), K.le.right(body, Tree.extra(z, path))))
    case By.Know.lab{}:
      K.ff(Le(By.More.cost(By.Know.lab{}, Pc.Size.r(z), body, Pap.cost(z, arg, k)), Nat.add(body, Tree.extra(z, path))), hp)
    case By.Know.imm{}:
      K.ff(Le(By.More.cost(By.Know.imm{}, Pc.Size.r(z), body, Pap.cost(z, arg, k)), Nat.add(body, Tree.extra(z, path))), hp)

def tree.bound(+pay: Nat, +charge: Nat, +body: Nat, +code: Nat, +w: Nat, +before: Nat, +after: Nat, +extra: Nat,
    own: Le(Nat.add(Nu.n320(), Nat.add(Nat.add(pay, 0n), Nat.add(body, charge))), Nat.add(w, before)),
    price: Le(code, Nat.add(body, extra)),
    fits: Le(Nat.add(before, extra), after)) ->
  Le(Nat.add(Nu.n320(), Nat.add(Nat.add(pay, 0n), Nat.add(code, charge))), Nat.add(w, after)):
  Li.lin([pay, charge, body, code, w, before, after, extra],
    [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}},
     Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{7n}}},
     Li.Hy{1n, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{7n}}, Li.Ex.v{6n}}],
    Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}},
    Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{6n}},
    {==}, (own, (price, (fits, {==}))))

# own: what the code costs with an argument
def tree.at(p: By.Know, z: Pc.Size, path: Bool, late: Bool, +k0: List<&2, Word(8n)>, +dead: Bool, +n: Nat, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +e: By.Know, +a: By.Know, +k: Nat, +hp: Pc.Is.list(p, z), +ha: {Nat.is_le(By.Price(a, Pc.Size.r(z)), Pc.A.most(path)) == True{} : Bool}, +hk: {Nat.is_le(k, 6n) == True{} : Bool}, hl: {late == False{} : Bool},
  +own: {Nat.is_le(Nat.add(Nu.n320(), Nat.add(Nat.add(Pc.Path.pay(path, n, z), 0n), Nat.add(Pc.Cost(c, z, [e, p, a], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot([Nv.Pend.arg{False{}}], Some{k0}, path, s, z))) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nu.n320(), Nat.add(Nat.add(Pc.Path.pay(path, n, z), 0n), Nat.add(Pc.Cost(Tree(k0, dead, c), z, [e, p, a], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Nil{}, Some{k0}, path, s, z))) == True{} : Bool}:
  match p z path late:
    case +p1 +z1 +path1 False{}:
      +body = Pc.Cost(c, z1, [e, p1, a], k, False{})
      +code = Pc.Cost(Tree(k0, dead, c), z1, [e, p1, a], k, False{})
      +arg = By.Price(a, Pc.Size.r(z1))
      +price = Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Pc.Size.r(z1)), Nat.mul(2n, Pc.Size.o(z1))))
      +bound = pap.bound(price, arg, Pc.A.most(path1), By.Late(True{}, Pc.Size.r(z1), Pc.Size.o(z1)), k, 1n+Pc.Size.r(z1), ha, hk)
      tree.bound(Pc.Path.pay(path1, n, z1), Pc.Charge(s), body, code, w,
        Pc.Pot([Nv.Pend.arg{False{}}], Some{k0}, path1, s, z1), Pc.Pot(Nil{}, Some{k0}, path1, s, z1), Tree.extra(z1, path1),
        own, tree.price(p1, z1, path1, body, arg, k, hp, bound), tree.fits(z1, path1, k0, s))
    case +p1 +z1 +path1 True{}:
      K.ff(Le(Nat.add(Nu.n320(), Nat.add(Nat.add(Pc.Path.pay(path1, n, z1), 0n), Nat.add(Pc.Cost(Tree(k0, dead, c), z1, [e, p1, a], k, True{}), Pc.Charge(s)))),
        Nat.add(w, Pc.Pot(Nil{}, Some{k0}, path1, s, z1))), Equal.sym(Bool, True{}, False{}, hl))

def tree.of(+z: Pc.Size, +path: Bool, +late: Bool, +k0: List<&2, Word(8n)>, +dead: Bool, +n: Nat, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, h: Pc.Place(Nil{}, Some{k0}, path, s, e, p, a, k, late, z),
  +own: {Nat.is_le(Nat.add(Nu.n320(), Nat.add(Nat.add(Pc.Path.pay(path, n, z), 0n), Nat.add(Pc.Cost(c, z, [e, p, a], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot([Nv.Pend.arg{False{}}], Some{k0}, path, s, z))) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nu.n320(), Nat.add(Nat.add(Pc.Path.pay(path, n, z), 0n), Nat.add(Pc.Cost(Tree(k0, dead, c), z, [e, p, a], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Nil{}, Some{k0}, path, s, z))) == True{} : Bool}:
  (h1, h2) = h
  (_, hp) = h1
  (h3, hl) = h2
  (ha, hk) = h3
  tree.at(p, z, path, late, k0, dead, n, s, c, w, e, a, k, hp, ha, hk, hl, own)

# LEMMA: a function in the case tree
def tree(raw: Bool, +z: Pc.Size, +path: Bool, +k0: List<&2, Word(8n)>, +n: Nat, +dead: Bool, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, own: Pc.Claim([Nv.Pend.arg{False{}}], Some{k0}, path, n, s, c, w, z)) ->
  Pc.Claim(Nil{}, Some{k0}, path, n, s, Pc.Out.of(raw, Nv.Fun.out(Nil{}, Some{k0}, dead, s, c)), w, z):
  match raw:
    case False{}:
      +e => +p => +a => +k => +late => +h => tree.of(z, path, late, k0, dead, n, s, c, w, e, p, a, k, h, own(e, p, a, k, late, h))
    case True{}:
      +e => +p => +a => +k => +late => +h => tree.of(z, path, late, k0, dead, n, s, c, w, e, p, a, k, h, own(e, p, a, k, late, h))

# LEMMA: with arguments that wait it is its own code
def wait(raw: Bool, -z: Pc.Size, -path: Bool, +d: Nv.Pend, +rest: List<&2, Nv.Pend>, +me: Pc.Me(), -n: Nat, +dead: Bool, +s: List<&2, Bool>, +c: Cd.Code, -w: Nat, own: Pc.Claim(Con{d, rest}, me, path, n, s, c, w, z)) ->
  Pc.Claim(Con{d, rest}, me, path, n, s, Pc.Out.of(raw, Nv.Fun.out(Con{d, rest}, me, dead, s, c)), w, z):
  match raw:
    case False{}:
      own
    case True{}:
      own
