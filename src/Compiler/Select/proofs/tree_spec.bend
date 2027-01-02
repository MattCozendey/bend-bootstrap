# selection: what the runtime does with an array
# ==============================================
#
# The codes Code.len, Code.at and Code.put call a function of the runtime. Each one does what Flow
# says of the array, which can be a flat one, a tree of cells, or no array at all.

import Base
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ../../../Shared/proofs/kit.bend as K

# r is none, and the heap goes on
def Lost(+x: Ss.Fix, +a: Nat, +h: Ss.Here, +r: Nt.Res) -> Data:
  Hp.Ex(Ss.Here, k => Gc.And({r == Ss.ret.none(k) : Nt.Res}, Gc.And(Ss.Here.live(x, k), Ss.Here.after(a, h, k))))

# r gives the value v of a term, or none when there is none, after at most a new words
def Finds(+x: Ss.Fix, +a: Nat, +h: Ss.Here, v: Maybe<&2, Fl.Val>, +r: Nt.Res) -> Data:
  match v:
    case Some{+v0}:
      Gc.And(Gc.And(K.Yes(Fl.Val.is_term(v0)), K.Yes(Re.is_good.value(v0))), Ss.Gives(x, a, h, Re.Tree.of(v0), r))
    case None{}:
      Lost(x, a, h, r)

# the word of the size v, or nil
def Size.wd(v: Maybe<&2, Fl.Val>) -> Nt.Wd:
  match v:
    case Some{v0}:
      Sl.Wd.of(v0)
    case None{}:
      Nt.Wd.nil{}

# the word of a U32
def Wu(+u: U32) -> Nt.Wd:
  Sl.Wd.of(Fl.Val.u32{u})

# LAW: how many elements the array v has
law size:
  for +x: Ss.Fix
  for +fine: Ss.Fix.fine(x)
  for +h: Ss.Here
  for +live: Ss.Here.live(x, h)
  for +v: Fl.Val
  for +term: K.Yes(Fl.Val.is_term(v))
  for +good: K.Yes(Re.Val.is_good(v, Re.Place.value{}))
  for +w: Nt.Wd
  for +holds: Ss.Here.holds(h, Re.Tree.of(v), w)
  for +n: Nat
  Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Ss.Helper.run(x, n, Sl.Rt.tree.size(), [w, Wu(1)], h)),
    {Ss.Helper.run(x, n, Sl.Rt.tree.size(), [w, Wu(1)], h) == Nt.Res.ret{Size.wd(Fl.Val.size(v)), Ss.Here.state(h)} : Nt.Res})

# LAW: the element b of the array v of a elements
law look:
  for +x: Ss.Fix
  for +fine: Ss.Fix.fine(x)
  for +h: Ss.Here
  for +live: Ss.Here.live(x, h)
  for +room: Ss.Here.room(h, Sl.Row.most())
  for +v: Fl.Val
  for +term: K.Yes(Fl.Val.is_term(v))
  for +good: K.Yes(Re.Val.is_good(v, Re.Place.value{}))
  for +a: U32
  for +b: U32
  for +w: Nt.Wd
  for +holds: Ss.Here.holds(h, Re.Tree.of(v), w)
  for +n: Nat
  Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Ss.Helper.run(x, n, Sl.Rt.tree.at(), [w, Wu(a), Wu(b)], h)),
    Finds(x, Sl.Row.most(), h, Fl.Val.look(v, U32.to_nat(a), U32.to_nat(b)), Ss.Helper.run(x, n, Sl.Rt.tree.at(), [w, Wu(a), Wu(b)], h)))

# LAW: the array v of a elements with y in place of the element b
law write:
  for +x: Ss.Fix
  for +fine: Ss.Fix.fine(x)
  for +h: Ss.Here
  for +live: Ss.Here.live(x, h)
  for +room: Ss.Here.room(h, Fl.Put.room())
  for +v: Fl.Val
  for +term: K.Yes(Fl.Val.is_term(v))
  for +good: K.Yes(Re.Val.is_good(v, Re.Place.value{}))
  for +a: U32
  for +b: U32
  for +y: Fl.Val
  for +termy: K.Yes(Fl.Val.is_term(y))
  for +goody: K.Yes(Re.Val.is_good(y, Re.Place.value{}))
  for +w: Nt.Wd
  for +holds: Ss.Here.holds(h, Re.Tree.of(v), w)
  for +u: Nt.Wd
  for +holdsy: Ss.Here.holds(h, Re.Tree.of(y), u)
  for +n: Nat
  Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Ss.Helper.run(x, n, Sl.Rt.tree.put(), [w, Wu(a), u, Wu(b)], h)),
    Finds(x, Fl.Put.room(), h, Fl.Val.write(v, U32.to_nat(a), U32.to_nat(b), y), Ss.Helper.run(x, n, Sl.Rt.tree.put(), [w, Wu(a), u, Wu(b)], h)))

# LAW: the element b of the array v, wrapped to its size
law near:
  for +x: Ss.Fix
  for +fine: Ss.Fix.fine(x)
  for +h: Ss.Here
  for +live: Ss.Here.live(x, h)
  for +room: Ss.Here.room(h, Sl.Row.most())
  for +v: Fl.Val
  for +term: K.Yes(Fl.Val.is_term(v))
  for +good: K.Yes(Re.Val.is_good(v, Re.Place.value{}))
  for +b: U32
  for +w: Nt.Wd
  for +holds: Ss.Here.holds(h, Re.Tree.of(v), w)
  for +n: Nat
  Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Ss.Helper.run(x, n, Sl.Rt.near.at(), [w, Wu(b)], h)),
    Finds(x, Sl.Row.most(), h, Fl.Val.wrap(Fl.Val.size(v), v, b, n0 => i0 => Fl.Val.look(v, n0, i0)), Ss.Helper.run(x, n, Sl.Rt.near.at(), [w, Wu(b)], h)))

# LAW: a value that is no array has no element, for any index
law near_none:
  for +x: Ss.Fix
  for +fine: Ss.Fix.fine(x)
  for +h: Ss.Here
  for +live: Ss.Here.live(x, h)
  for +v: Fl.Val
  for +term: K.Yes(Fl.Val.is_term(v))
  for +good: K.Yes(Re.Val.is_good(v, Re.Place.value{}))
  for +no: {Fl.Val.size(v) == None{} : Maybe<&2, Fl.Val>}
  for +w: Nt.Wd
  for +holds: Ss.Here.holds(h, Re.Tree.of(v), w)
  for +z: Nt.Wd
  for +n: Nat
  Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Ss.Helper.run(x, n, Sl.Rt.near.at(), [w, z], h)),
    Finds(x, Sl.Row.most(), h, None{}, Ss.Helper.run(x, n, Sl.Rt.near.at(), [w, z], h)))

# LAW: and it takes none
law near_put_none:
  for +x: Ss.Fix
  for +fine: Ss.Fix.fine(x)
  for +h: Ss.Here
  for +live: Ss.Here.live(x, h)
  for +v: Fl.Val
  for +term: K.Yes(Fl.Val.is_term(v))
  for +good: K.Yes(Re.Val.is_good(v, Re.Place.value{}))
  for +no: {Fl.Val.size(v) == None{} : Maybe<&2, Fl.Val>}
  for +w: Nt.Wd
  for +holds: Ss.Here.holds(h, Re.Tree.of(v), w)
  for +z: Nt.Wd
  for +u: Nt.Wd
  for +n: Nat
  Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Ss.Helper.run(x, n, Sl.Rt.near.put(), [w, z, u], h)),
    Finds(x, Fl.Put.room(), h, None{}, Ss.Helper.run(x, n, Sl.Rt.near.put(), [w, z, u], h)))

# whether v has no element at the index that b gives
def Near.skips(+v: Fl.Val, +b: U32) -> Bool:
  Maybe.is_none(&2, Fl.Val, Fl.Val.wrap(Fl.Val.size(v), v, b, n0 => i0 => Fl.Val.look(v, n0, i0)))

# LAW: the array v with y in place of the same element
law near_put:
  for +x: Ss.Fix
  for +fine: Ss.Fix.fine(x)
  for +h: Ss.Here
  for +live: Ss.Here.live(x, h)
  for +room: Ss.Here.room(h, Fl.Put.room())
  for +v: Fl.Val
  for +term: K.Yes(Fl.Val.is_term(v))
  for +good: K.Yes(Re.Val.is_good(v, Re.Place.value{}))
  for +b: U32
  for +y: Fl.Val
  for +termy: K.Yes(Fl.Val.is_term(y) || Near.skips(v, b))
  for +goody: K.Yes(Re.Val.is_good(y, Re.Place.value{}))
  for +w: Nt.Wd
  for +holds: Ss.Here.holds(h, Re.Tree.of(v), w)
  for +u: Nt.Wd
  for +holdsy: Ss.Here.holds(h, Re.Tree.of(y), u)
  for +n: Nat
  Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Ss.Helper.run(x, n, Sl.Rt.near.put(), [w, Wu(b), u], h)),
    Finds(x, Fl.Put.room(), h, Fl.Val.wrap(Fl.Val.size(v), v, b, n0 => i0 => Fl.Val.write(v, n0, i0, y)), Ss.Helper.run(x, n, Sl.Rt.near.put(), [w, Wu(b), u], h)))
