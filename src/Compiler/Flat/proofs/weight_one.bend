# flat: what a term with no or one part costs
# ===========================================
#
# The laws const, ref, ref_list, var and ann of weight_spec.bend.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../../Shared/proofs/lin.bend as Li
import ./bytes.bend as By
import ../../../Shared/proofs/nums.bend as Nu
import ./weight_place.bend as Pc
import ./weight_low.bend as Lo
import ./weight_spec.bend as Ws

# Constants
# ---------

def price.const(a: Cd.Atom, -e: By.Know, -r: Nat, no: Pc.Ok(Ws.Atom.is_old(a, 0n))) -> {Nat.is_le(By.Atom.price(a, [e], r), 8n) == True{} : Bool}:
  match a:
    case Cd.Atom.loc{i}:
      match i:
        case 0n:
          Empty.absurd({Nat.is_le(By.Atom.price(Cd.Atom.loc{0n}, [e], r), 8n) == True{} : Bool}, {(%no : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case 1n+ip:
          {==}
    case Cd.Atom.lab{k}:
      {==}
    case Cd.Atom.rfl{}:
      {==}
    case Cd.Atom.opq{}:
      {==}
    case Cd.Atom.nil{}:
      {==}
    case Cd.Atom.glo{k1}:
      {==}
    case Cd.Atom.bad{}:
      {==}

def ret.le(z: Pc.Size, late: Bool, +k: Nat, +p: Nat, hk: Pc.State(k, late, z), hp: {Nat.is_le(p, 8n) == True{} : Bool}) -> {Nat.is_le(Nat.add(Nu.n320(), Nat.add(Nat.add(8n, Nat.add(By.Late(late, Pc.Size.r(z), Pc.Size.o(z)), Nat.add(Nat.mul(2n, k), p))), 0n)), Nat.add(Nu.n192(), Pc.Low.pot(False{}, Nil{}, z))) == True{} : Bool}:
  match z late:
    case Pc.Size.small{} False{}:
      Li.lin([k, p], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.k{0n}}}, Li.Ex.k{Nu.n352()}, {==}, (hk, (hp, {==})))
    case Pc.Size.small{} True{}:
      Li.lin([k, p], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n16()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.k{0n}}}, Li.Ex.k{Nu.n352()}, {==}, (hk, (hp, {==})))
    case Pc.Size.mid{} False{}:
      Li.lin([k, p], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.k{0n}}}, Li.Ex.k{Nu.n356()}, {==}, (hk, (hp, {==})))
    case Pc.Size.mid{} True{}:
      Li.lin([k, p], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{3n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n18()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.k{0n}}}, Li.Ex.k{Nu.n356()}, {==}, (hk, (hp, {==})))
    case Pc.Size.large{} False{}:
      Li.lin([k, p], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.k{0n}}}, Li.Ex.k{Nu.n368()}, {==}, (hk, (hp, {==})))
    case Pc.Size.large{} True{}:
      Li.lin([k, p], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n23()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.k{0n}}}, Li.Ex.k{Nu.n368()}, {==}, (hk, (hp, {==})))

# a constant that is given back
def const.low(+z: Pc.Size, +a: Cd.Atom, +no: Pc.Ok(Ws.Atom.is_old(a, 0n))) -> Pc.Low(False{}, Nil{}, Cd.Code.ret{a}, Nu.n192(), z):
  +e => +k => +late => he => hk => ret.le(z, late, k, By.Atom.price(a, [e], Pc.Size.r(z)), hk, price.const(a, e, Pc.Size.r(z), no))

def Ws.const(z, a, raw, no):
  match raw:
    case False{}:
      const.low(z, a, no)
    case True{}:
      Lo.low.up(Nil{}, Cd.Code.ret{a}, Nu.n192(), z, const.low(z, a, no))

# Names of defs
# -------------

def jump.le(z: Pc.Size, late: Bool, +k: Nat, hk: Pc.State(k, late, z)) -> {Nat.is_le(Nat.add(Nu.n320(), Nat.add(Nat.add(5n, Nat.add(By.Late(late, Pc.Size.r(z), Pc.Size.o(z)), k)), 0n)), Nat.add(Nu.n448(), Pc.Low.pot(False{}, Nil{}, z))) == True{} : Bool}:
  match z late:
    case Pc.Size.small{} False{}:
      Li.lin([k], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{0n}}, Li.Ex.k{0n}}}, Li.Ex.k{Nu.n608()}, {==}, (hk, {==}))
    case Pc.Size.small{} True{}:
      Li.lin([k], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{2n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{13n}, Li.Ex.v{0n}}, Li.Ex.k{0n}}}, Li.Ex.k{Nu.n608()}, {==}, (hk, {==}))
    case Pc.Size.mid{} False{}:
      Li.lin([k], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{0n}}, Li.Ex.k{0n}}}, Li.Ex.k{Nu.n612()}, {==}, (hk, {==}))
    case Pc.Size.mid{} True{}:
      Li.lin([k], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{3n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{15n}, Li.Ex.v{0n}}, Li.Ex.k{0n}}}, Li.Ex.k{Nu.n612()}, {==}, (hk, {==}))
    case Pc.Size.large{} False{}:
      Li.lin([k], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{0n}}, Li.Ex.k{0n}}}, Li.Ex.k{Nu.n624()}, {==}, (hk, {==}))
    case Pc.Size.large{} True{}:
      Li.lin([k], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n20()}, Li.Ex.v{0n}}, Li.Ex.k{0n}}}, Li.Ex.k{Nu.n624()}, {==}, (hk, {==}))

def stuck.le(z: Pc.Size, late: Bool) -> {Nat.is_le(Nat.add(Nu.n320(), Nat.add(Nat.add(2n, By.Late(late, Pc.Size.r(z), Pc.Size.o(z))), 0n)), Nat.add(Nu.n448(), Pc.Low.pot(False{}, Nil{}, z))) == True{} : Bool}:
  match z late:
    case Pc.Size.small{} False{}:
      {==}
    case Pc.Size.small{} True{}:
      {==}
    case Pc.Size.mid{} False{}:
      {==}
    case Pc.Size.mid{} True{}:
      {==}
    case Pc.Size.large{} False{}:
      {==}
    case Pc.Size.large{} True{}:
      {==}

def jump.low(+k: List<&2, Word(8n)>, +z: Pc.Size) -> Pc.Low(False{}, Nil{}, Cd.Code.jump{k}, Nu.n448(), z):
  +e => +n => +late => he => hk => jump.le(z, late, n, hk)

def stuck.low(+z: Pc.Size) -> Pc.Low(False{}, Nil{}, Cd.Code.stuck{}, Nu.n448(), z):
  +e => +n => +late => he => hk => stuck.le(z, late)

def glo.low(raw: Bool, +z: Pc.Size, +a: Cd.Atom, +no: Pc.Ok(Ws.Atom.is_old(a, 0n))) -> Pc.Low(raw, Nil{}, Cd.Code.ret{a}, Nu.n448(), z):
  match raw:
    case False{}:
      Lo.low.more(False{}, Nil{}, Cd.Code.ret{a}, Nu.n192(), Nu.n448(), z, const.low(z, a, no), {==})
    case True{}:
      Lo.low.more(True{}, Nil{}, Cd.Code.ret{a}, Nu.n192(), Nu.n448(), z, Lo.low.up(Nil{}, Cd.Code.ret{a}, Nu.n192(), z, const.low(z, a, no)), {==})

def Ws.ref(z, k, g, raw):
  match g raw:
    case Some{Nv.Sig.fun{_}} False{}:
      glo.low(False{}, z, Cd.Atom.glo{k}, {==})
    case Some{Nv.Sig.fun{_}} True{}:
      glo.low(True{}, z, Cd.Atom.glo{k}, {==})
    case Some{Nv.Sig.run{}} +raw0:
      Lo.runs(raw0, z, Nil{}, Cd.Code.jump{k}, Nu.n448(), (jump.low(k, Pc.Size.small{}), (jump.low(k, Pc.Size.mid{}), jump.low(k, Pc.Size.large{}))))
    case None{} +raw0:
      Lo.runs(raw0, z, Nil{}, Cd.Code.stuck{}, Nu.n448(), (stuck.low(Pc.Size.small{}), (stuck.low(Pc.Size.mid{}), stuck.low(Pc.Size.large{}))))

def nil.le(z: Pc.Size, late: Bool, +k: Nat, hk: Pc.State(k, late, z)) -> {Nat.is_le(Nat.add(0n, Nat.add(Nat.add(8n, Nat.add(By.Late(late, Pc.Size.r(z), Pc.Size.o(z)), Nat.add(Nat.mul(2n, k), 8n))), 0n)), Nu.n448()) == True{} : Bool}:
  match z late:
    case Pc.Size.small{} False{}:
      Li.lin([k], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}}, Li.Ex.k{0n}}, Li.Ex.k{Nu.n448()}, {==}, (hk, {==}))
    case Pc.Size.small{} True{}:
      Li.lin([k], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{2n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n16()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}}, Li.Ex.k{0n}}, Li.Ex.k{Nu.n448()}, {==}, (hk, {==}))
    case Pc.Size.mid{} False{}:
      Li.lin([k], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}}, Li.Ex.k{0n}}, Li.Ex.k{Nu.n448()}, {==}, (hk, {==}))
    case Pc.Size.mid{} True{}:
      Li.lin([k], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{3n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n18()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}}, Li.Ex.k{0n}}, Li.Ex.k{Nu.n448()}, {==}, (hk, {==}))
    case Pc.Size.large{} False{}:
      Li.lin([k], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}}, Li.Ex.k{0n}}, Li.Ex.k{Nu.n448()}, {==}, (hk, {==}))
    case Pc.Size.large{} True{}:
      Li.lin([k], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n23()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}}, Li.Ex.k{0n}}, Li.Ex.k{Nu.n448()}, {==}, (hk, {==}))

def Ws.ref_list(z, k, g):
  match g:
    case Some{Nv.Sig.fun{_}}:
      ok => +e => +n => +late => he => hk => ({==}, nil.le(z, late, n, hk))
    case Some{Nv.Sig.run{}}:
      no => K.ff(@+e: By.Know -> @+n: Nat -> @+late: Bool -> Pc.Is.env(Nil{}, e, z) -> Pc.State(n, late, z) -> K.P2(Pc.Ok(True{}), {Nat.is_le(Nat.add(0n, Nat.add(Pc.Cost(Cd.Code.stuck{}, z, [e], n, late), 0n)), Nu.n448()) == True{} : Bool}), no)
    case None{}:
      no => K.ff(@+e: By.Know -> @+n: Nat -> @+late: Bool -> Pc.Is.env(Nil{}, e, z) -> Pc.State(n, late, z) -> K.P2(Pc.Ok(True{}), {Nat.is_le(Nat.add(0n, Nat.add(Pc.Cost(Cd.Code.stuck{}, z, [e], n, late), 0n)), Nu.n448()) == True{} : Bool}), no)

# Variables
# ---------

def one.len(i: Nat) -> {Pc.Len(Nv.Mask.one(i)) == 1n+i : Nat}:
  match i:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, n => 1n+n, Pc.Len(Nv.Mask.one(p)), 1n+p, one.len(p))

def one.charge(i: Nat) -> {Nat.is_le(Pc.Charge(Nv.Mask.one(i)), Nat.mul(Nu.n256(), i)) == True{} : Bool}:
  match i:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Nat, Pc.Len(Nv.Mask.one(p)), 1n+p, one.len(p)) : {Nat.is_le(Nat.mul(_, Nu.n256()), Nat.mul(Nu.n256(), 1n+p)) == True{} : Bool}
      %Li.mul.flip(Nu.n256(), 1n+p) : {Nat.is_le(_, Nat.mul(Nu.n256(), 1n+p)) == True{} : Bool}
      K.le.refl(Nat.mul(Nu.n256(), 1n+p))

# the code of a variable: it opens the list, and gives its head back or runs it
def Code(run: Bool) -> Cd.Code:
  match run:
    case False{}:
      Cd.Code.open{Cd.Atom.loc{0n}, Cd.Code.ret{Cd.Atom.loc{1n}}}
    case True{}:
      Cd.Code.open{Cd.Atom.loc{0n}, Cd.Code.eval{Cd.Atom.loc{1n}}}

def var.le(e: By.Know, run: Bool, z: Pc.Size, late: Bool, +k: Nat, +c: Nat, +j: Nat, hc: {Nat.is_le(c, j) == True{} : Bool}, he: Pc.Is.list(e, z), hk: Pc.State(k, late, z)) -> {Nat.is_le(Nat.add(Nu.n320(), Nat.add(Pc.Cost(Code(run), z, [e], k, late), c)), Nat.add(Nat.add(Nu.n448(), j), Pc.Low.pot(False{}, [True{}], z))) == True{} : Bool}:
  match e run z late:
    case By.Know.at{+x} False{} Pc.Size.small{} False{}:
      Li.lin([k, c, j, x], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n16()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{2n}}}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n25()}}, {==}, (hk, (hc, (he, {==}))))
    case By.Know.nil{} False{} Pc.Size.small{} False{}:
      Li.lin([k, c, j], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n40()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{2n}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n25()}}, {==}, (hk, (hc, {==})))
    case By.Know.list{+a, +b} False{} Pc.Size.small{} False{}:
      (h1, _) = he
      Li.lin([k, c, j, By.Price(a, 1n)], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{3n}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n25()}}, {==}, (hk, (hc, (h1, {==}))))
    case By.Know.at{+x} False{} Pc.Size.small{} True{}:
      Li.lin([k, c, j, x], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n24()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{2n}}}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n25()}}, {==}, (hk, (hc, (he, {==}))))
    case By.Know.nil{} False{} Pc.Size.small{} True{}:
      Li.lin([k, c, j], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n48()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{2n}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n25()}}, {==}, (hk, (hc, {==})))
    case By.Know.list{+a, +b} False{} Pc.Size.small{} True{}:
      (h1, _) = he
      Li.lin([k, c, j, By.Price(a, 1n)], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n16()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{3n}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n25()}}, {==}, (hk, (hc, (h1, {==}))))
    case By.Know.at{+x} False{} Pc.Size.mid{} False{}:
      Li.lin([k, c, j, x], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n20()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{3n}}}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n76()}}, {==}, (hk, (hc, (he, {==}))))
    case By.Know.nil{} False{} Pc.Size.mid{} False{}:
      Li.lin([k, c, j], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n44()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{3n}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n76()}}, {==}, (hk, (hc, {==})))
    case By.Know.list{+a, +b} False{} Pc.Size.mid{} False{}:
      (h1, _) = he
      Li.lin([k, c, j, By.Price(a, 2n)], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{3n}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n76()}}, {==}, (hk, (hc, (h1, {==}))))
    case By.Know.at{+x} False{} Pc.Size.mid{} True{}:
      Li.lin([k, c, j, x], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{3n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n30()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{3n}}}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n76()}}, {==}, (hk, (hc, (he, {==}))))
    case By.Know.nil{} False{} Pc.Size.mid{} True{}:
      Li.lin([k, c, j], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{3n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n54()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{3n}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n76()}}, {==}, (hk, (hc, {==})))
    case By.Know.list{+a, +b} False{} Pc.Size.mid{} True{}:
      (h1, _) = he
      Li.lin([k, c, j, By.Price(a, 2n)], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{3n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n18()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{3n}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n76()}}, {==}, (hk, (hc, (h1, {==}))))
    case By.Know.at{+x} False{} Pc.Size.large{} False{}:
      Li.lin([k, c, j, x], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n32()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{6n}}}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n190()}}, {==}, (hk, (hc, (he, {==}))))
    case By.Know.nil{} False{} Pc.Size.large{} False{}:
      Li.lin([k, c, j], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n56()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{6n}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n190()}}, {==}, (hk, (hc, {==})))
    case By.Know.list{+a, +b} False{} Pc.Size.large{} False{}:
      (h1, _) = he
      Li.lin([k, c, j, By.Price(a, 5n)], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{3n}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n190()}}, {==}, (hk, (hc, (h1, {==}))))
    case By.Know.at{+x} False{} Pc.Size.large{} True{}:
      Li.lin([k, c, j, x], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{6n}}}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n190()}}, {==}, (hk, (hc, (he, {==}))))
    case By.Know.nil{} False{} Pc.Size.large{} True{}:
      Li.lin([k, c, j], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n71()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{6n}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n190()}}, {==}, (hk, (hc, {==})))
    case By.Know.list{+a, +b} False{} Pc.Size.large{} True{}:
      (h1, _) = he
      Li.lin([k, c, j, By.Price(a, 5n)], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n23()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{3n}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n190()}}, {==}, (hk, (hc, (h1, {==}))))
    case By.Know.at{+x} True{} Pc.Size.small{} False{}:
      Li.lin([k, c, j, x], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n16()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{Nu.n50()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{Nu.n16()}}}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n25()}}, {==}, (hk, (hc, (he, {==}))))
    case By.Know.nil{} True{} Pc.Size.small{} False{}:
      Li.lin([k, c, j], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n82()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{Nu.n16()}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n25()}}, {==}, (hk, (hc, {==})))
    case By.Know.list{+a, +b} True{} Pc.Size.small{} False{}:
      (h1, _) = he
      Li.lin([k, c, j, By.Price(a, 1n)], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{8n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n50()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{8n, Li.Ex.v{3n}}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n25()}}, {==}, (hk, (hc, (h1, {==}))))
    case By.Know.at{+x} True{} Pc.Size.small{} True{}:
      Li.lin([k, c, j, x], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n24()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{Nu.n50()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{Nu.n16()}}}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n25()}}, {==}, (hk, (hc, (he, {==}))))
    case By.Know.nil{} True{} Pc.Size.small{} True{}:
      Li.lin([k, c, j], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n90()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{Nu.n16()}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n25()}}, {==}, (hk, (hc, {==})))
    case By.Know.list{+a, +b} True{} Pc.Size.small{} True{}:
      (h1, _) = he
      Li.lin([k, c, j, By.Price(a, 1n)], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{8n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n74()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{8n, Li.Ex.v{3n}}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n25()}}, {==}, (hk, (hc, (h1, {==}))))
    case By.Know.at{+x} True{} Pc.Size.mid{} False{}:
      Li.lin([k, c, j, x], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n20()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{Nu.n50()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{Nu.n24()}}}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n76()}}, {==}, (hk, (hc, (he, {==}))))
    case By.Know.nil{} True{} Pc.Size.mid{} False{}:
      Li.lin([k, c, j], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n86()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{Nu.n24()}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n76()}}, {==}, (hk, (hc, {==})))
    case By.Know.list{+a, +b} True{} Pc.Size.mid{} False{}:
      (h1, _) = he
      Li.lin([k, c, j, By.Price(a, 2n)], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{8n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n50()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{8n, Li.Ex.v{3n}}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n76()}}, {==}, (hk, (hc, (h1, {==}))))
    case By.Know.at{+x} True{} Pc.Size.mid{} True{}:
      Li.lin([k, c, j, x], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.k{3n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n30()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{Nu.n50()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{Nu.n24()}}}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n76()}}, {==}, (hk, (hc, (he, {==}))))
    case By.Know.nil{} True{} Pc.Size.mid{} True{}:
      Li.lin([k, c, j], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.k{3n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n96()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{Nu.n24()}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n76()}}, {==}, (hk, (hc, {==})))
    case By.Know.list{+a, +b} True{} Pc.Size.mid{} True{}:
      (h1, _) = he
      Li.lin([k, c, j, By.Price(a, 2n)], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.k{3n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{8n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n80()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{8n, Li.Ex.v{3n}}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n76()}}, {==}, (hk, (hc, (h1, {==}))))
    case By.Know.at{+x} True{} Pc.Size.large{} False{}:
      Li.lin([k, c, j, x], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n32()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{Nu.n50()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{Nu.n48()}}}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n190()}}, {==}, (hk, (hc, (he, {==}))))
    case By.Know.nil{} True{} Pc.Size.large{} False{}:
      Li.lin([k, c, j], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n98()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{Nu.n48()}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n190()}}, {==}, (hk, (hc, {==})))
    case By.Know.list{+a, +b} True{} Pc.Size.large{} False{}:
      (h1, _) = he
      Li.lin([k, c, j, By.Price(a, 5n)], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{8n, Li.Ex.v{3n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n50()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{8n, Li.Ex.v{3n}}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n190()}}, {==}, (hk, (hc, (h1, {==}))))
    case By.Know.at{+x} True{} Pc.Size.large{} True{}:
      Li.lin([k, c, j, x], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{Nu.n50()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{Nu.n48()}}}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n190()}}, {==}, (hk, (hc, (he, {==}))))
    case By.Know.nil{} True{} Pc.Size.large{} True{}:
      Li.lin([k, c, j], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n113()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{Nu.n48()}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n190()}}, {==}, (hk, (hc, {==})))
    case By.Know.list{+a, +b} True{} Pc.Size.large{} True{}:
      (h1, _) = he
      Li.lin([k, c, j, By.Price(a, 5n)], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{8n, Li.Ex.v{3n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n95()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{8n, Li.Ex.v{3n}}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n448()}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n190()}}, {==}, (hk, (hc, (h1, {==}))))
    case By.Know.lab{} +r +z0 +l:
      K.ff({Nat.is_le(Nat.add(Nu.n320(), Nat.add(Pc.Cost(Code(r), z0, [By.Know.lab{}], k, l), c)), Nat.add(Nat.add(Nu.n448(), j), Pc.Low.pot(False{}, [True{}], z0))) == True{} : Bool}, he)
    case By.Know.imm{} +r +z0 +l:
      K.ff({Nat.is_le(Nat.add(Nu.n320(), Nat.add(Pc.Cost(Code(r), z0, [By.Know.imm{}], k, l), c)), Nat.add(Nat.add(Nu.n448(), j), Pc.Low.pot(False{}, [True{}], z0))) == True{} : Bool}, he)

def var.low(i: Nat, +run: Bool, +z: Pc.Size) -> Pc.Low(False{}, Nv.Mask.one(i), Code(run), Nat.add(Nu.n448(), Nat.mul(Nu.n256(), i)), z):
  match i:
    case 0n:
      +e => +k => +late => he => hk => var.le(e, run, z, late, k, Pc.Charge(Nv.Mask.one(0n)), 0n, one.charge(0n), he, hk)
    case 1n+(+p):
      +e => +k => +late => he => hk => var.le(e, run, z, late, k, Pc.Charge(Nv.Mask.one(1n+p)), Nat.mul(Nu.n256(), 1n+p), one.charge(1n+p), he, hk)

def Ws.var(z, i, t, raw):
  match t raw:
    case Some{False{}} False{}:
      var.low(i, False{}, z)
    case Some{False{}} True{}:
      Lo.low.up(Nv.Mask.one(i), Code(False{}), Nat.add(Nu.n448(), Nat.mul(Nu.n256(), i)), z, var.low(i, False{}, z))
    case Some{True{}} False{}:
      var.low(i, True{}, z)
    case Some{True{}} True{}:
      Lo.low.up(Nv.Mask.one(i), Code(False{}), Nat.add(Nu.n448(), Nat.mul(Nu.n256(), i)), z, var.low(i, False{}, z))
    case None{} False{}:
      Lo.low.more(False{}, Nil{}, Cd.Code.stuck{}, Nu.n448(), Nat.add(Nu.n448(), Nat.mul(Nu.n256(), i)), z, stuck.low(z), K.le.add(Nu.n448(), Nat.mul(Nu.n256(), i)))
    case None{} True{}:
      Lo.low.more(True{}, Nil{}, Cd.Code.ret{Cd.Atom.bad{}}, Nu.n448(), Nat.add(Nu.n448(), Nat.mul(Nu.n256(), i)), z, glo.low(True{}, z, Cd.Atom.bad{}, {==}), K.le.add(Nu.n448(), Nat.mul(Nu.n256(), i)))

# A term with its type
# --------------------

def Ws.ann(z, raw, x, w, val):
  match x:
    case Nv.Out{+s, +c, _, _, _}:
      Lo.runs(raw, z, s, c, Nat.add(Nu.n512(), w), Lo.lows.claims(s, c, w, Nu.n512(), val, {==}))
