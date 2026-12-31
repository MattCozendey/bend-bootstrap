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

def fresh.at(b: Bool, +live: H.Regions(), +k: Nat, +v: H.Backing, +i: Nat, +same: {Nat.is_eq(k, i) == b : Bool}, ok: Slots(live, Nil{}, k)) -> Slot.Valid(Nil{}, i, 1n+k, Tn.Tree.nat.get(~H.Backing, Tn.Tree.nat.add(~H.Backing, live, k, v), i)):
  match b:
    case True{}:
      %K.eq.nat(k, i, same) : Slot.Valid(Nil{}, _, 1n+k, Tn.Tree.nat.get(~H.Backing, Tn.Tree.nat.add(~H.Backing, live, k, v), _))
      %Equal.sym(Maybe<&2, H.Backing>, Tn.Tree.nat.get(~H.Backing, Tn.Tree.nat.add(~H.Backing, live, k, v), k), Some{v},
        Tp.get.same(~H.Backing, live, k, v)) : Slot.Valid(Nil{}, k, 1n+k, _)
      K.lt.next(k)
    case False{}:
      %Equal.sym(Maybe<&2, H.Backing>, Tn.Tree.nat.get(~H.Backing, Tn.Tree.nat.add(~H.Backing, live, k, v), i),
        Tn.Tree.nat.get(~H.Backing, live, i), Tp.get.other(~H.Backing, live, k, i, v, same)) : Slot.Valid(Nil{}, i, 1n+k, _)
      fresh.other(i, k, Tn.Tree.nat.get(~H.Backing, live, i), ok(i))

def reused.at(b: Bool, +live: H.Regions(), +k: Nat, +xs: List<&2, Nat>, +next: Nat, +v: H.Backing, +i: Nat, +same: {Nat.is_eq(k, i) == b : Bool}, ok: Slots(live, Con{k, xs}, next)) -> Slot.Valid(xs, i, next, Tn.Tree.nat.get(~H.Backing, Tn.Tree.nat.add(~H.Backing, live, k, v), i)):
  match b:
    case True{}:
      %K.eq.nat(k, i, same) : Slot.Valid(xs, _, next, Tn.Tree.nat.get(~H.Backing, Tn.Tree.nat.add(~H.Backing, live, k, v), _))
      %Equal.sym(Maybe<&2, H.Backing>, Tn.Tree.nat.get(~H.Backing, Tn.Tree.nat.add(~H.Backing, live, k, v), k), Some{v},
        Tp.get.same(~H.Backing, live, k, v)) : Slot.Valid(xs, k, next, _)
      reuse.here(k, next, xs, Tn.Tree.nat.get(~H.Backing, live, k), v, ok(k))
    case False{}:
      %Equal.sym(Maybe<&2, H.Backing>, Tn.Tree.nat.get(~H.Backing, Tn.Tree.nat.add(~H.Backing, live, k, v), i),
        Tn.Tree.nat.get(~H.Backing, live, i), Tp.get.other(~H.Backing, live, k, i, v, same)) : Slot.Valid(xs, i, next, _)
      reuse.other(k, i, next, xs, Tn.Tree.nat.get(~H.Backing, live, i), same, ok(i))

def issued.valid(+t: C.Table, +owner: Maybe<&2, Nat>, a: Nat, n: Nat, ok: Table.Valid(t)) -> Issued.valid(C.Table.issue(t, owner, a, n)):
  match t:
    case C.Table{live, Nil{}, +next, stamp, top}:
      +addr = Bool.pick(Nat, Maybe.is_some(&2, Nat, owner), a, top)
      +i => fresh.at(Nat.is_eq(next, i), live, next, H.Backing{owner, stamp, addr, n}, i, {==}, ok)
    case C.Table{live, Con{+k, xs}, next, stamp, top}:
      +addr = Bool.pick(Nat, Maybe.is_some(&2, Nat, owner), a, top)
      +i => reused.at(Nat.is_eq(k, i), live, k, xs, next, H.Backing{owner, stamp, addr, n}, i, {==}, ok)

def release.at(b: Bool, +live: H.Regions(), +k: Nat, +xs: List<&2, Nat>, +next: Nat, +i: Nat, +v: H.Backing, made: {Tn.Tree.nat.get(~H.Backing, live, k) == Some{v} : Maybe<&2, H.Backing>}, +same: {Nat.is_eq(k, i) == b : Bool}, ok: Slots(live, xs, next)) -> Slot.Valid(Con{k, xs}, i, next, Tn.Tree.nat.get(~H.Backing, Tn.Tree.nat.set(~Maybe<&2, H.Backing>, ~None{}, live, k, None{}), i)):
  match b:
    case True{}:
      %K.eq.nat(k, i, same) : Slot.Valid(Con{k, xs}, _, next, Tn.Tree.nat.get(~H.Backing, Tn.Tree.nat.set(~Maybe<&2, H.Backing>, ~None{}, live, k, None{}), _))
      %Equal.sym(Maybe<&2, H.Backing>, Tn.Tree.nat.get(~H.Backing, Tn.Tree.nat.set(~Maybe<&2, H.Backing>, ~None{}, live, k, None{}), k), None{},
        Tp.nat.same(~Maybe<&2, H.Backing>, ~None{}, live, k, None{})) : Slot.Valid(Con{k, xs}, k, next, _)
      %Equal.sym(Bool, Nat.is_eq(k, k), True{}, K.eq.refl(k)) : {Slot.mark(_, False{}, b => Slot.ok(xs, k, next, b)) == True{} : Bool}
      %made : Slot.Valid(xs, k, next, _)
      ok(k)
    case False{}:
      %Equal.sym(Maybe<&2, H.Backing>, Tn.Tree.nat.get(~H.Backing, Tn.Tree.nat.set(~Maybe<&2, H.Backing>, ~None{}, live, k, None{}), i),
        Tn.Tree.nat.get(~H.Backing, live, i), Tp.nat.other(~Maybe<&2, H.Backing>, ~None{}, live, k, i, None{}, same)) : Slot.Valid(Con{k, xs}, i, next, _)
      %Equal.sym(Bool, Nat.is_eq(k, i), False{}, same) :
        {Slot.mark(_, Maybe.is_some(&2, H.Backing, Tn.Tree.nat.get(~H.Backing, live, i)), b => Slot.ok(xs, i, next, b)) == True{} : Bool}
      ok(i)

def release.if(ok: Bool, +live: H.Regions(), +k: Nat, +xs: List<&2, Nat>, +next: Nat, stamp: Nat, top: Nat, local: List<&2, Nat>, +v: H.Backing, made: {Tn.Tree.nat.get(~H.Backing, live, k) == Some{v} : Maybe<&2, H.Backing>}, valid: Slots(live, xs, next)) -> Released(stamp, Bool.pick(Maybe<&2, C.Changed>, ok, Some{C.Changed{C.Table{Tn.Tree.nat.set(~Maybe<&2, H.Backing>, ~None{}, live, k, None{}), Con{k, xs}, next, stamp, top}, local}}, None{})):
  match ok:
    case True{}:
      R => part => part(+i => release.at(Nat.is_eq(k, i), live, k, xs, next, i, v, made, {==}, valid))({==})
    case False{}:
      Unit{}

def release.one(+t: C.Table, +ls: List<&2, Nat>, +k: Nat, g: Nat, n: Nat, +old: Maybe<&2, H.Backing>, made: {Tn.Tree.nat.get(~H.Backing, C.Table.live(t), k) == old : Maybe<&2, H.Backing>}, ok: Table.Valid(t)) -> Released(Table.fresh(t), C.Changed.drop(C.Changed{t, ls}, k, g, n, old)):
  match t old:
    case C.Table{live, xs, next, stamp, top} Some{H.Backing{+owner, +version, +a, +length}}:
      remove = Bool.pick(List<&2, Nat>, Maybe.is_some(&2, Nat, owner), ls, Con{a, ls})
      release.if(Nat.is_eq(g, version) && Nat.is_eq(n, length), live, k, xs, next, stamp, top, remove,
        H.Backing{owner, version, a, length}, made, ok)
    case C.Table{_, _, _, _, _} None{}:
      Unit{}

def release.test(b: Bool, +s: Nat, +result: Maybe<&2, C.Changed>, ok: Released(s, result)) -> Released(s, Bool.pick(Maybe<&2, C.Changed>, b, result, None{})):
  match b:
    case True{}:
      ok
    case False{}:
      Unit{}

def release.all(xs: List<&2, H.Range>, +s: Nat, +c: Maybe<&2, C.Changed>, ok: Released(s, c)) -> Released(s, C.Changed.apply(xs, c)):
  match xs c:
    case Nil{} _:
      ok
    case Con{H.Range{+k, +g, 0n, +n}, +rest} Some{C.Changed{+t, +ls}}:
      ok(Released(s, C.Changed.apply(rest, C.Changed.drop(C.Changed{t, ls}, k, g, n,
        Tn.Tree.nat.get(~H.Backing, C.Table.live(t), k)))), valid => eq =>
        release.all(rest, s, C.Changed.drop(C.Changed{t, ls}, k, g, n, Tn.Tree.nat.get(~H.Backing, C.Table.live(t), k)),
          (%eq : Released(_, C.Changed.drop(C.Changed{t, ls}, k, g, n, Tn.Tree.nat.get(~H.Backing, C.Table.live(t), k)));
            release.one(t, ls, k, g, n, Tn.Tree.nat.get(~H.Backing, C.Table.live(t), k), {==}, valid))))
    case Con{H.Range{_, _, 0n, _}, _} None{}:
      Unit{}
    case Con{H.Range{_, _, 1n+_, _}, _} _:
      Unit{}

def release.valid(+t: C.Table, change: H.Change, ok: Table.Valid(t)) -> Released(Table.fresh(t), C.Table.change(t, change)):
  match change:
    case H.Change{keep, +drop}:
      release.test(C.Table.keep(keep, t), Table.fresh(t), C.Changed.apply(drop, Some{C.Changed{t, Nil{}}}),
        release.all(drop, Table.fresh(t), Some{C.Changed{t, Nil{}}}, R => part => part(ok)({==})))
