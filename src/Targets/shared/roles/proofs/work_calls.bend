# roles: the calls that a helper works on
# =======================================
#
# A list of one value has the word of this value. So the values of a call that came can be those that main has, or lists of one
# of them (Offer.same of state.bend), and the words are the same.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ./state.bend as St

def level.tree(+y: Fl.Val, +u: Fl.Val, h: St.Level.same(y, u)) -> {Re.Tree.of(y) == Re.Tree.of(u) : Gc.Tree}:
  match h:
    case Inl{e}: Equal.cong(Fl.Val, Gc.Tree, v => Re.Tree.of(v), y, u, e)
    case Inr{e}: Equal.cong(Fl.Val, Gc.Tree, v => Re.Tree.of(v), Fl.Val.con{y, Fl.Val.nil{}}, u, e)

def levels.con(+x: Fl.Val, +xs: Fl.Val, +y: Fl.Val, +ys: Fl.Val, +a: {Re.Tree.of(x) == Re.Tree.of(y) : Gc.Tree}, t: Gc.And({Re.Val.tree(xs, True{}) == Re.Val.tree(ys, True{}) : Gc.Tree}, {Fl.Val.length(xs) == Fl.Val.length(ys) : Nat})) -> Gc.And({Re.Val.tree(Fl.Val.con{x, xs}, True{}) == Re.Val.tree(Fl.Val.con{y, ys}, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.con{x, xs}) == Fl.Val.length(Fl.Val.con{y, ys}) : Nat}):
  match t:
    case Tuple{b, c}:
      ((%a : {Gc.Tree.con{Re.Tree.of(x), Re.Val.tree(xs, True{})} == Gc.Tree.con{_, Re.Val.tree(ys, True{})} : Gc.Tree}; %b : {Gc.Tree.con{Re.Tree.of(x), Re.Val.tree(xs, True{})} == Gc.Tree.con{Re.Tree.of(x), _} : Gc.Tree}; {==}),
        (%c : {1n+Fl.Val.length(xs) == 1n+_ : Nat}; {==}))

# FACT: the words of both are the same, and as many
def levels.tree(vs: Fl.Val, us: Fl.Val, h: St.Levels.same(vs, us)) -> Gc.And({Re.Val.tree(vs, True{}) == Re.Val.tree(us, True{}) : Gc.Tree}, {Fl.Val.length(vs) == Fl.Val.length(us) : Nat}):
  match vs us h:
    case Fl.Val.con{+x, +xs} Fl.Val.con{+y, +ys} Tuple{+a, +b}:
      +t = {levels.tree(xs, ys, b) : Gc.And({Re.Val.tree(xs, True{}) == Re.Val.tree(ys, True{}) : Gc.Tree}, {Fl.Val.length(xs) == Fl.Val.length(ys) : Nat})}
      levels.con(x, xs, y, ys, level.tree(x, y, a), t)
    case Fl.Val.nil{} Fl.Val.nil{} _: ({==}, {==})
    case Fl.Val.lab{+p1} +us k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.lab{p1}, True{}) == Re.Val.tree(us, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.lab{p1}) == Fl.Val.length(us) : Nat}), k)
    case Fl.Val.rfl{} +us k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.rfl{}, True{}) == Re.Val.tree(us, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.rfl{}) == Fl.Val.length(us) : Nat}), k)
    case Fl.Val.opq{} +us k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.opq{}, True{}) == Re.Val.tree(us, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.opq{}) == Fl.Val.length(us) : Nat}), k)
    case Fl.Val.tup{+p1, +p2, +p3} +us k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.tup{p1, p2, p3}, True{}) == Re.Val.tree(us, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.tup{p1, p2, p3}) == Fl.Val.length(us) : Nat}), k)
    case Fl.Val.ctor{+p1, +p2} +us k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.ctor{p1, p2}, True{}) == Re.Val.tree(us, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.ctor{p1, p2}) == Fl.Val.length(us) : Nat}), k)
    case Fl.Val.nat{+p1} +us k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.nat{p1}, True{}) == Re.Val.tree(us, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.nat{p1}) == Fl.Val.length(us) : Nat}), k)
    case Fl.Val.u32{+p1} +us k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.u32{p1}, True{}) == Re.Val.tree(us, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.u32{p1}) == Fl.Val.length(us) : Nat}), k)
    case Fl.Val.word{+p1, +p2} +us k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.word{p1, p2}, True{}) == Re.Val.tree(us, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.word{p1, p2}) == Fl.Val.length(us) : Nat}), k)
    case Fl.Val.odd{+p1} +us k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.odd{p1}, True{}) == Re.Val.tree(us, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.odd{p1}) == Fl.Val.length(us) : Nat}), k)
    case Fl.Val.fun{+p1, +p2} +us k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.fun{p1, p2}, True{}) == Re.Val.tree(us, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.fun{p1, p2}) == Fl.Val.length(us) : Nat}), k)
    case Fl.Val.exp{+p1, +p2} +us k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.exp{p1, p2}, True{}) == Re.Val.tree(us, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.exp{p1, p2}) == Fl.Val.length(us) : Nat}), k)
    case Fl.Val.con{+x, +xs} Fl.Val.lab{+p1} k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.con{x, xs}, True{}) == Re.Val.tree(Fl.Val.lab{p1}, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.con{x, xs}) == Fl.Val.length(Fl.Val.lab{p1}) : Nat}), k)
    case Fl.Val.con{+x, +xs} Fl.Val.rfl{} k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.con{x, xs}, True{}) == Re.Val.tree(Fl.Val.rfl{}, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.con{x, xs}) == Fl.Val.length(Fl.Val.rfl{}) : Nat}), k)
    case Fl.Val.con{+x, +xs} Fl.Val.opq{} k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.con{x, xs}, True{}) == Re.Val.tree(Fl.Val.opq{}, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.con{x, xs}) == Fl.Val.length(Fl.Val.opq{}) : Nat}), k)
    case Fl.Val.con{+x, +xs} Fl.Val.tup{+p1, +p2, +p3} k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.con{x, xs}, True{}) == Re.Val.tree(Fl.Val.tup{p1, p2, p3}, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.con{x, xs}) == Fl.Val.length(Fl.Val.tup{p1, p2, p3}) : Nat}), k)
    case Fl.Val.con{+x, +xs} Fl.Val.ctor{+p1, +p2} k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.con{x, xs}, True{}) == Re.Val.tree(Fl.Val.ctor{p1, p2}, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.con{x, xs}) == Fl.Val.length(Fl.Val.ctor{p1, p2}) : Nat}), k)
    case Fl.Val.con{+x, +xs} Fl.Val.nat{+p1} k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.con{x, xs}, True{}) == Re.Val.tree(Fl.Val.nat{p1}, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.con{x, xs}) == Fl.Val.length(Fl.Val.nat{p1}) : Nat}), k)
    case Fl.Val.con{+x, +xs} Fl.Val.u32{+p1} k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.con{x, xs}, True{}) == Re.Val.tree(Fl.Val.u32{p1}, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.con{x, xs}) == Fl.Val.length(Fl.Val.u32{p1}) : Nat}), k)
    case Fl.Val.con{+x, +xs} Fl.Val.word{+p1, +p2} k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.con{x, xs}, True{}) == Re.Val.tree(Fl.Val.word{p1, p2}, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.con{x, xs}) == Fl.Val.length(Fl.Val.word{p1, p2}) : Nat}), k)
    case Fl.Val.con{+x, +xs} Fl.Val.odd{+p1} k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.con{x, xs}, True{}) == Re.Val.tree(Fl.Val.odd{p1}, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.con{x, xs}) == Fl.Val.length(Fl.Val.odd{p1}) : Nat}), k)
    case Fl.Val.con{+x, +xs} Fl.Val.fun{+p1, +p2} k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.con{x, xs}, True{}) == Re.Val.tree(Fl.Val.fun{p1, p2}, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.con{x, xs}) == Fl.Val.length(Fl.Val.fun{p1, p2}) : Nat}), k)
    case Fl.Val.con{+x, +xs} Fl.Val.exp{+p1, +p2} k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.con{x, xs}, True{}) == Re.Val.tree(Fl.Val.exp{p1, p2}, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.con{x, xs}) == Fl.Val.length(Fl.Val.exp{p1, p2}) : Nat}), k)
    case Fl.Val.con{+x, +xs} Fl.Val.nil{} k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.con{x, xs}, True{}) == Re.Val.tree(Fl.Val.nil{}, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.con{x, xs}) == Fl.Val.length(Fl.Val.nil{}) : Nat}), k)
    case Fl.Val.nil{} Fl.Val.lab{+p1} k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.nil{}, True{}) == Re.Val.tree(Fl.Val.lab{p1}, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.nil{}) == Fl.Val.length(Fl.Val.lab{p1}) : Nat}), k)
    case Fl.Val.nil{} Fl.Val.rfl{} k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.nil{}, True{}) == Re.Val.tree(Fl.Val.rfl{}, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.nil{}) == Fl.Val.length(Fl.Val.rfl{}) : Nat}), k)
    case Fl.Val.nil{} Fl.Val.opq{} k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.nil{}, True{}) == Re.Val.tree(Fl.Val.opq{}, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.nil{}) == Fl.Val.length(Fl.Val.opq{}) : Nat}), k)
    case Fl.Val.nil{} Fl.Val.tup{+p1, +p2, +p3} k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.nil{}, True{}) == Re.Val.tree(Fl.Val.tup{p1, p2, p3}, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.nil{}) == Fl.Val.length(Fl.Val.tup{p1, p2, p3}) : Nat}), k)
    case Fl.Val.nil{} Fl.Val.ctor{+p1, +p2} k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.nil{}, True{}) == Re.Val.tree(Fl.Val.ctor{p1, p2}, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.nil{}) == Fl.Val.length(Fl.Val.ctor{p1, p2}) : Nat}), k)
    case Fl.Val.nil{} Fl.Val.nat{+p1} k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.nil{}, True{}) == Re.Val.tree(Fl.Val.nat{p1}, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.nil{}) == Fl.Val.length(Fl.Val.nat{p1}) : Nat}), k)
    case Fl.Val.nil{} Fl.Val.u32{+p1} k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.nil{}, True{}) == Re.Val.tree(Fl.Val.u32{p1}, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.nil{}) == Fl.Val.length(Fl.Val.u32{p1}) : Nat}), k)
    case Fl.Val.nil{} Fl.Val.word{+p1, +p2} k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.nil{}, True{}) == Re.Val.tree(Fl.Val.word{p1, p2}, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.nil{}) == Fl.Val.length(Fl.Val.word{p1, p2}) : Nat}), k)
    case Fl.Val.nil{} Fl.Val.odd{+p1} k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.nil{}, True{}) == Re.Val.tree(Fl.Val.odd{p1}, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.nil{}) == Fl.Val.length(Fl.Val.odd{p1}) : Nat}), k)
    case Fl.Val.nil{} Fl.Val.fun{+p1, +p2} k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.nil{}, True{}) == Re.Val.tree(Fl.Val.fun{p1, p2}, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.nil{}) == Fl.Val.length(Fl.Val.fun{p1, p2}) : Nat}), k)
    case Fl.Val.nil{} Fl.Val.exp{+p1, +p2} k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.nil{}, True{}) == Re.Val.tree(Fl.Val.exp{p1, p2}, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.nil{}) == Fl.Val.length(Fl.Val.exp{p1, p2}) : Nat}), k)
    case Fl.Val.nil{} Fl.Val.con{+y, +ys} k: Empty.absurd(Gc.And({Re.Val.tree(Fl.Val.nil{}, True{}) == Re.Val.tree(Fl.Val.con{y, ys}, True{}) : Gc.Tree}, {Fl.Val.length(Fl.Val.nil{}) == Fl.Val.length(Fl.Val.con{y, ys}) : Nat}), k)

# The calls by their tickets
# --------------------------

# the values of a call are what the checked steps of Flow make
def Offer.good(u: Pa.Offer) -> Data:
  match u:
    case Pa.Offer{_, +vs, _}: Ss.T(Re.Val.is_good(vs, Re.Place.held{}))

def Works.good(us: Ro.Table(Pa.Offer)) -> Data:
  match us:
    case Nil{}: Unit
    case Con{Ro.Row{_, u}, rest}: Gc.And(Offer.good(u), Works.good(rest))

# us has a call for o at k
def Has(+us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer) -> Data:
  Hp.Ex(Pa.Offer, u => Gc.And({Ro.Table.get(~Pa.Offer, us, k) == Some{u} : Maybe<&2, Pa.Offer>}, Gc.And(St.Offer.same(o, u), Offer.good(u))))

def has.later(+u1: Pa.Offer, +more: Ro.Table(Pa.Offer), +j: U32, +k: U32, +o: Pa.Offer, +eb: {U32.is_eq(j, k) == False{} : Bool}, h: Has(more, k, o)) -> Has(Con{Ro.Row{j, u1}, more}, k, o):
  match h:
    case Tuple{+u, Tuple{+e, rest}}:
      (u, ((%Equal.sym(Bool, U32.is_eq(j, k), False{}, eb) : {Bool.pick(Maybe<&2, Pa.Offer>, _, Some{u1}, Ro.Table.get(~Pa.Offer, more, k)) == Some{u} : Maybe<&2, Pa.Offer>}; e), rest))

def has.row(b: Bool, +o1: Pa.Offer, +u1: Pa.Offer, +rest: Ro.Table(Pa.Offer), +more: Ro.Table(Pa.Offer), +j: U32, +k: U32, +o: Pa.Offer, +eb: {U32.is_eq(j, k) == b : Bool}, +so: St.Offer.same(o1, u1), +g: Offer.good(u1), e: {Bool.pick(Maybe<&2, Pa.Offer>, b, Some{o1}, Ro.Table.get(~Pa.Offer, rest, k)) == Some{o} : Maybe<&2, Pa.Offer>},
  next: {Ro.Table.get(~Pa.Offer, rest, k) == Some{o} : Maybe<&2, Pa.Offer>} -> Has(more, k, o)) -> Has(Con{Ro.Row{j, u1}, more}, k, o):
  match b:
    case True{}:
      (u1, ((%Equal.sym(Bool, U32.is_eq(j, k), True{}, eb) : {Bool.pick(Maybe<&2, Pa.Offer>, _, Some{u1}, Ro.Table.get(~Pa.Offer, more, k)) == Some{u1} : Maybe<&2, Pa.Offer>}; {==}), ((%K.some.inj(Pa.Offer, o1, o, e) : St.Offer.same(_, u1); so), g)))
    case False{}: has.later(u1, more, j, k, o, eb, next(e))

# FACT: a call of the talk has one of us
def works.at(work: Ro.Table(Pa.Offer), us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, hs: St.Works.same(work, us), hg: Works.good(us), e: {Ro.Table.get(~Pa.Offer, work, k) == Some{o} : Maybe<&2, Pa.Offer>}) -> Has(us, k, o):
  match work us hs hg:
    case Nil{} +us _ _: K.none.some(Pa.Offer, Has(us, k, o), o, e)
    case Con{Ro.Row{+j0, +o1}, +rest} Nil{} no _: Empty.absurd(Has(Nil{}, k, o), no)
    case Con{Ro.Row{+j0, +o1}, +rest} Con{Ro.Row{+j, +u1}, +more} Tuple{+ej, Tuple{+so, +hs}} Tuple{+g, +hg}:
      has.row(U32.is_eq(j, k), o1, u1, rest, more, j, k, o, {==}, so, g, (%ej : {Bool.pick(Maybe<&2, Pa.Offer>, U32.is_eq(_, k), Some{o1}, Ro.Table.get(~Pa.Offer, rest, k)) == Some{o} : Maybe<&2, Pa.Offer>}; e), e2 => works.at(rest, more, k, o, hs, hg, e2))
