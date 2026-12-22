import Base
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Native/impl.bend as Nt
import ./bytes.bend as By
import ./weight_place.bend as Pc
import ./weight_spec.bend as Ws

def Le(a: Nat, b: Nat) -> Data:
  Pc.Le(a, b)

# n lists that nothing reads, and then no result
def Many(n: Nat) -> Cd.Code:
  match n:
    case 0n:
      Cd.Code.stuck{}
    case 1n+p:
      Cd.Code.con{Cd.Atom.nil{}, Cd.Atom.nil{}, Many(p)}

def H() -> Nv.Out:
  Nv.Out{Nil{}, Cd.Code.stuck{}, Cd.Code.stuck{}, Cd.Code.stuck{}, Nv.Spine.none{}}

def D() -> Nv.Out:
  Nv.Out{Nil{}, Many(22n), Many(22n), Cd.Code.stuck{}, Nv.Spine.none{}}

def Ds() -> List<&2, Nv.Pend>:
  [Nv.Pend.two{False{}}]

def Me() -> Pc.Me():
  Some{Nil{}}

def Mode() -> Nv.Mode:
  Nv.Mat.mode(Nv.Pend.some(Ds()), Some{15n})

def hit.no(late: Bool, z: Pc.Size, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, pl: Pc.Place(Nv.Mat.hit(Mode(), Nv.Pend.some(Ds())), Me(), Nil{}, e, p, a, k, late, z)) -> Le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(True{}, 0n, z), Pc.Fields.pay(Nv.Mat.hit(Mode(), Nv.Pend.some(Ds())))), Nat.add(Pc.Cost(Pc.Out.of(False{}, H()), z, Pc.Env.of(Nv.Mat.hit(Mode(), Nv.Pend.some(Ds())), Me(), e, p, a), k, late), 0n))), Nat.add(1202n, Pc.Pot(Nv.Mat.hit(Mode(), Nv.Pend.some(Ds())), Me(), True{}, Nil{}, z))):
  match late z:
    case False{} Pc.Size.small{}:
      {==}
    case False{} Pc.Size.mid{}:
      {==}
    case False{} Pc.Size.large{}:
      {==}
    case True{} Pc.Size.small{}:
      (_, x) = pl
      (_, y) = x
      Empty.absurd(Le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(True{}, 0n, Pc.Size.small{}), Pc.Fields.pay(Nv.Mat.hit(Mode(), Nv.Pend.some(Ds())))), Nat.add(Pc.Cost(Pc.Out.of(False{}, H()), Pc.Size.small{}, Pc.Env.of(Nv.Mat.hit(Mode(), Nv.Pend.some(Ds())), Me(), e, p, a), k, True{}), 0n))), Nat.add(1202n, Pc.Pot(Nv.Mat.hit(Mode(), Nv.Pend.some(Ds())), Me(), True{}, Nil{}, Pc.Size.small{}))), (%y : (b => Bool.pick(Type, b, Empty, Unit))(_); Unit{} : Empty))
    case True{} Pc.Size.mid{}:
      (_, x) = pl
      (_, y) = x
      Empty.absurd(Le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(True{}, 0n, Pc.Size.mid{}), Pc.Fields.pay(Nv.Mat.hit(Mode(), Nv.Pend.some(Ds())))), Nat.add(Pc.Cost(Pc.Out.of(False{}, H()), Pc.Size.mid{}, Pc.Env.of(Nv.Mat.hit(Mode(), Nv.Pend.some(Ds())), Me(), e, p, a), k, True{}), 0n))), Nat.add(1202n, Pc.Pot(Nv.Mat.hit(Mode(), Nv.Pend.some(Ds())), Me(), True{}, Nil{}, Pc.Size.mid{}))), (%y : (b => Bool.pick(Type, b, Empty, Unit))(_); Unit{} : Empty))
    case True{} Pc.Size.large{}:
      (_, x) = pl
      (_, y) = x
      Empty.absurd(Le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(True{}, 0n, Pc.Size.large{}), Pc.Fields.pay(Nv.Mat.hit(Mode(), Nv.Pend.some(Ds())))), Nat.add(Pc.Cost(Pc.Out.of(False{}, H()), Pc.Size.large{}, Pc.Env.of(Nv.Mat.hit(Mode(), Nv.Pend.some(Ds())), Me(), e, p, a), k, True{}), 0n))), Nat.add(1202n, Pc.Pot(Nv.Mat.hit(Mode(), Nv.Pend.some(Ds())), Me(), True{}, Nil{}, Pc.Size.large{}))), (%y : (b => Bool.pick(Type, b, Empty, Unit))(_); Unit{} : Empty))

def miss.no(late: Bool, z: Pc.Size, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, pl: Pc.Place(Nv.Mat.miss(Mode(), Nv.Pend.some(Ds())), Me(), Nil{}, e, p, a, k, late, z)) -> Le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(False{}, 0n, z), Pc.Fields.pay(Nv.Mat.miss(Mode(), Nv.Pend.some(Ds())))), Nat.add(Pc.Cost(Pc.Out.of(False{}, D()), z, Pc.Env.of(Nv.Mat.miss(Mode(), Nv.Pend.some(Ds())), Me(), e, p, a), k, late), 0n))), Nat.add(408n, Pc.Pot(Nv.Mat.miss(Mode(), Nv.Pend.some(Ds())), Me(), False{}, Nil{}, z))):
  match late z:
    case False{} Pc.Size.small{}:
      {==}
    case False{} Pc.Size.mid{}:
      {==}
    case False{} Pc.Size.large{}:
      {==}
    case True{} Pc.Size.small{}:
      (_, x) = pl
      (_, y) = x
      Empty.absurd(Le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(False{}, 0n, Pc.Size.small{}), Pc.Fields.pay(Nv.Mat.miss(Mode(), Nv.Pend.some(Ds())))), Nat.add(Pc.Cost(Pc.Out.of(False{}, D()), Pc.Size.small{}, Pc.Env.of(Nv.Mat.miss(Mode(), Nv.Pend.some(Ds())), Me(), e, p, a), k, True{}), 0n))), Nat.add(408n, Pc.Pot(Nv.Mat.miss(Mode(), Nv.Pend.some(Ds())), Me(), False{}, Nil{}, Pc.Size.small{}))), (%y : (b => Bool.pick(Type, b, Empty, Unit))(_); Unit{} : Empty))
    case True{} Pc.Size.mid{}:
      (_, x) = pl
      (_, y) = x
      Empty.absurd(Le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(False{}, 0n, Pc.Size.mid{}), Pc.Fields.pay(Nv.Mat.miss(Mode(), Nv.Pend.some(Ds())))), Nat.add(Pc.Cost(Pc.Out.of(False{}, D()), Pc.Size.mid{}, Pc.Env.of(Nv.Mat.miss(Mode(), Nv.Pend.some(Ds())), Me(), e, p, a), k, True{}), 0n))), Nat.add(408n, Pc.Pot(Nv.Mat.miss(Mode(), Nv.Pend.some(Ds())), Me(), False{}, Nil{}, Pc.Size.mid{}))), (%y : (b => Bool.pick(Type, b, Empty, Unit))(_); Unit{} : Empty))
    case True{} Pc.Size.large{}:
      (_, x) = pl
      (_, y) = x
      Empty.absurd(Le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(False{}, 0n, Pc.Size.large{}), Pc.Fields.pay(Nv.Mat.miss(Mode(), Nv.Pend.some(Ds())))), Nat.add(Pc.Cost(Pc.Out.of(False{}, D()), Pc.Size.large{}, Pc.Env.of(Nv.Mat.miss(Mode(), Nv.Pend.some(Ds())), Me(), e, p, a), k, True{}), 0n))), Nat.add(408n, Pc.Pot(Nv.Mat.miss(Mode(), Nv.Pend.some(Ds())), Me(), False{}, Nil{}, Pc.Size.large{}))), (%y : (b => Bool.pick(Type, b, Empty, Unit))(_); Unit{} : Empty))

def hit(z: Pc.Size) -> Pc.Claim(Nv.Mat.hit(Mode(), Nv.Pend.some(Ds())), Me(), True{}, 0n, Pc.Out.needs(H()), Pc.Out.of(False{}, H()), 1202n, z):
  +e => +p => +a => +k => +late => pl => hit.no(late, z, e, p, a, k, pl)

def miss(z: Pc.Size) -> Pc.Claim(Nv.Mat.miss(Mode(), Nv.Pend.some(Ds())), Me(), False{}, 0n, Pc.Out.needs(D()), Pc.Out.of(False{}, D()), 408n, z):
  +e => +p => +a => +k => +late => pl => miss.no(late, z, e, p, a, k, pl)

def Succ() -> List<&2, Word(8n)>:
  @SUCC

def Whole() -> Nv.Out:
  Nv.Mat.out(Me(), Ds(), Mode(), Succ(), H(), D())

# the claim of the law in one place, where it does not hold
def wrong(-e: By.Know) -> {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(True{}, 1n, Pc.Size.large{}), 0n), Nat.add(Pc.Cost(Pc.Out.of(False{}, Whole()), Pc.Size.large{}, [By.Know.nil{}, By.Know.at{7n}, By.Know.at{7n}], 6n, False{}), 0n))),
    Nat.add(Nat.add(576n, Nat.add(1202n, 408n)), Pc.Pot(Ds(), Me(), True{}, Nil{}, Pc.Size.large{}))) == False{} : Bool}:
  {==}
