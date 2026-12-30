import Base
import ../control.bend as C
import ../Model/host.bend as H
import ../../../Shared/tree_nat.bend as Tn
import ../../../Shared/proofs/tree_nat.bend as Tp
import ../../../Shared/proofs/kit.bend as K

# Count one use of a slot for either a live entry or a place in the free
# list. Two uses are invalid. A used slot is below the allocation frontier.
def Slot.mark(same: Bool, used: Bool, more: Bool -> Bool) -> Bool:
  match same used:
    case True{} True{}:
      False{}
    case True{} False{}:
      more(True{})
    case False{} previous:
      more(previous)

def Slot.ok(free: List<&2, Nat>, +i: Nat, next: Nat, used: Bool) -> Bool:
  match free:
    case Nil{}:
      Bool.not(used) || Nat.is_lt(i, next)
    case Con{k, rest}:
      Slot.mark(Nat.is_eq(k, i), used, old => Slot.ok(rest, i, next, old))

def Slot.Valid(free: List<&2, Nat>, +i: Nat, next: Nat, value: Maybe<&2, H.Backing>) -> Data:
  {Slot.ok(free, i, next, Maybe.is_some(&2, H.Backing, value)) == True{} : Bool}

def Slots(live: H.Regions(), free: List<&2, Nat>, next: Nat) -> Type:
  @+i: Nat -> Slot.Valid(free, i, next, Tn.Tree.nat.get(~H.Backing, live, i))

def Table.Valid(t: C.Table) -> Type:
  match t:
    case C.Table{live, free, next, _, _}:
      Slots(live, free, next)

def Table.fresh(t: C.Table) -> Nat:
  match t:
    case C.Table{_, _, _, stamp, _}:
      stamp

def Table.empty(t: C.Table, i: Nat) -> Data:
  {Tn.Tree.nat.get(~H.Backing, C.Table.live(t), i) == None{} : Maybe<&2, H.Backing>}

def Issued.empty(t: C.Table, got: C.Issued) -> Data:
  match got:
    case C.Issued{_, H.Range{i, _, _, _}}:
      Table.empty(t, i)

def Issued.valid(got: C.Issued) -> Type:
  match got:
    case C.Issued{after, _}:
      Table.Valid(after)

def Issued.new(+stamp: Nat, got: C.Issued) -> Data:
  match got:
    case C.Issued{after, H.Range{_, gen, _, _}}:
      K.P2({gen == stamp : Nat}, {Table.fresh(after) == 1n+stamp : Nat})

def Released(stamp: Nat, got: Maybe<&2, C.Changed>) -> Type:
  match got:
    case Some{C.Changed{+after, _}}:
      @-R: Type -> (Table.Valid(after) -> {Table.fresh(after) == stamp : Nat} -> R) -> R
    case None{}:
      Unit

def valid.new() -> Table.Valid(C.Table.new()):
  +i => {==}

def new.slot(+i: Nat, +old: Maybe<&2, H.Backing>, h: Slot.Valid(Nil{}, i, i, old)) -> {old == None{} : Maybe<&2, H.Backing>}:
  match old:
    case None{}:
      {==}
    case Some{x}:
      K.ft({Some{x} == None{} : Maybe<&2, H.Backing>},
        Equal.trans(Bool, True{}, Nat.is_eq(i, i), False{}, Equal.sym(Bool, Nat.is_eq(i, i), True{}, K.eq.refl(i)), K.lt.ne(i, i, h)))

def old.slot(+i: Nat, next: Nat, rest: List<&2, Nat>, +old: Maybe<&2, H.Backing>, h: Slot.Valid(Con{i, rest}, i, next, old)) -> {old == None{} : Maybe<&2, H.Backing>}:
  match old:
    case None{}:
      {==}
    case Some{x}:
      K.ff({Some{x} == None{} : Maybe<&2, H.Backing>},
        (%K.eq.refl(i) : {Slot.mark(_, True{}, b => Slot.ok(rest, i, next, b)) == True{} : Bool}; h))

def issued.empty(+t: C.Table, owner: Maybe<&2, Nat>, a: Nat, n: Nat, ok: Table.Valid(t)) -> Issued.empty(t, C.Table.issue(t, owner, a, n)):
  match t:
    case C.Table{live, Nil{}, +next, _, _}:
      new.slot(next, Tn.Tree.nat.get(~H.Backing, live, next), ok(next))
    case C.Table{live, Con{+i, xs}, next, _, _}:
      old.slot(i, next, xs, Tn.Tree.nat.get(~H.Backing, live, i), ok(i))

def issued.new(+t: C.Table, owner: Maybe<&2, Nat>, a: Nat, n: Nat) -> Issued.new(Table.fresh(t), C.Table.issue(t, owner, a, n)):
  match t:
    case C.Table{_, Nil{}, _, _, _}:
      Tuple{{==}, {==}}
    case C.Table{_, Con{_, _}, _, _, _}:
      Tuple{{==}, {==}}

def fresh.other(+i: Nat, +next: Nat, +old: Maybe<&2, H.Backing>, h: Slot.Valid(Nil{}, i, next, old)) -> Slot.Valid(Nil{}, i, 1n+next, old):
  match old:
    case None{}:
      {==}
    case Some{_}:
      K.lt.succ(i, next, h)

def reuse.here(+i: Nat, +next: Nat, +rest: List<&2, Nat>, +old: Maybe<&2, H.Backing>, v: H.Backing, h: Slot.Valid(Con{i, rest}, i, next, old)) -> Slot.Valid(rest, i, next, Some{v}):
  match old:
    case None{}:
      %K.eq.refl(i) : {Slot.mark(_, False{}, b => Slot.ok(rest, i, next, b)) == True{} : Bool}
      h
    case Some{x}:
      K.ff(Slot.Valid(rest, i, next, Some{v}),
        (%K.eq.refl(i) : {Slot.mark(_, True{}, b => Slot.ok(rest, i, next, b)) == True{} : Bool}; h))

def reuse.other(+i: Nat, +j: Nat, +next: Nat, +rest: List<&2, Nat>, +old: Maybe<&2, H.Backing>, apart: {Nat.is_eq(i, j) == False{} : Bool}, h: Slot.Valid(Con{i, rest}, j, next, old)) -> Slot.Valid(rest, j, next, old):
  %apart : {Slot.mark(_, Maybe.is_some(&2, H.Backing, old), b => Slot.ok(rest, j, next, b)) == True{} : Bool}
  h
