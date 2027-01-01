# The steps of the start, one after the other
# ===========================================
#
# Goes of ./lanes_boot_steps.bend: nothing is a way, two ways are one way, and so a place that is reached gives the next one.
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Code/impl.bend as Cd
import ../../Link/proofs/boot_line.bend as Ln
import ../../Link/proofs/rel.bend as Re
import ./lanes_boot_steps.bend as Bs
import ./lanes_boots.bend as B
import ./lanes_x2.bend as X

def Gs() -> Data:
  Ln.Grants()

def After(xs: Gs(), +ys: Gs()) -> Gs():
  match xs:
    case Nil{}:
      ys
    case Con{x, r}:
      Con{x, After(r, ys)}

def none(ds: Bs.Dos(), +z: X.Fixed, +s: Ln.State) -> Bs.Goes(ds, z, s, Nil{}, ds, s):
  match ds:
    case Nil{}:
      ({==}, ({==}, {==}))
    case Con{Ln.Do.ask{_, _}, _}:
      Inl{({==}, ({==}, {==}))}
    case Con{Ln.Do.less{_, _}, _}:
      Inl{({==}, ({==}, {==}))}
    case Con{Ln.Do.set{_, _}, _}:
      Inl{({==}, ({==}, {==}))}
    case Con{Ln.Do.said{_}, _}:
      Inl{({==}, ({==}, {==}))}

# nothing, and then a way
def halts(+ds: Bs.Dos(), +z: X.Fixed, +s: Ln.State, +xs: Gs(), +ds1: Bs.Dos(), +s1: Ln.State, +ys: Gs(), +ds2: Bs.Dos(), +s2: Ln.State, h: Bs.Halts(ds, s, xs, ds1, s1), g: Bs.Goes(ds1, z, s1, ys, ds2, s2)) -> Bs.Goes(ds, z, s, After(xs, ys), ds2, s2):
  (e0, (e1, e2)) = h
  %Equal.sym(Gs(), xs, Nil{}, e0) : Bs.Goes(ds, z, s, After(_, ys), ds2, s2)
  %e1 : Bs.Goes(_, z, s, ys, ds2, s2)
  %e2 : Bs.Goes(ds1, z, _, ys, ds2, s2)
  g

def then(ds: Bs.Dos(), +z: X.Fixed, +s: Ln.State, +xs: Gs(), +ds1: Bs.Dos(), +s1: Ln.State, +ys: Gs(), +ds2: Bs.Dos(), +s2: Ln.State, h: Bs.Goes(ds, z, s, xs, ds1, s1), g: Bs.Goes(ds1, z, s1, ys, ds2, s2)) -> Bs.Goes(ds, z, s, After(xs, ys), ds2, s2):
  match ds h:
    case Nil{} h:
      halts(Nil{}, z, s, xs, ds1, s1, ys, ds2, s2, h, g)
    case Con{Ln.Do.ask{+b, +req}, +rest} Inl{h}:
      halts(Con{Ln.Do.ask{b, req}, rest}, z, s, xs, ds1, s1, ys, ds2, s2, h, g)
    case Con{Ln.Do.ask{+b, +req}, +rest} Inr{Tuple{+x, Tuple{+us, Tuple{Tuple{e, d}, h}}}}:
      Inr{(x, (After(us, ys), ((Equal.cong(Gs(), Gs(), l => After(l, ys), xs, Con{x, us}, e), d), then(rest, z, Bs.Answered(z, b, req, s, x), us, ds1, s1, ys, ds2, s2, h, g))))}
    case Con{Ln.Do.less{+k, +on}, +rest} Inl{h}:
      halts(Con{Ln.Do.less{k, on}, rest}, z, s, xs, ds1, s1, ys, ds2, s2, h, g)
    case Con{Ln.Do.less{+k, +on}, +rest} Inr{Inl{Tuple{e, h}}}:
      Inr{Inl{(e, halts(Nil{}, z, s, xs, ds1, s1, ys, ds2, s2, h, g))}}
    case Con{Ln.Do.less{+k, +on}, +rest} Inr{Inr{Tuple{e, h}}}:
      Inr{Inr{(e, then(rest, z, s, xs, ds1, s1, ys, ds2, s2, h, g))}}
    case Con{Ln.Do.set{+i, +x}, +rest} Inl{h}:
      halts(Con{Ln.Do.set{i, x}, rest}, z, s, xs, ds1, s1, ys, ds2, s2, h, g)
    case Con{Ln.Do.set{+i, +x}, +rest} Inr{h}:
      Inr{then(rest, z, Ln.State.put(s, i, Re.Lo(Bs.Nums(z), x), Re.Hi(Bs.Nums(z), x)), xs, ds1, s1, ys, ds2, s2, h, g)}
    case Con{Ln.Do.said{+i}, +rest} Inl{h}:
      halts(Con{Ln.Do.said{i}, rest}, z, s, xs, ds1, s1, ys, ds2, s2, h, g)
    case Con{Ln.Do.said{+i}, +rest} Inr{h}:
      Inr{then(rest, z, Ln.State.put(s, i, Ln.State.ans(s), 0), xs, ds1, s1, ys, ds2, s2, h, g)}

def reach(+z: X.Fixed, +ds1: Bs.Dos(), +s1: Ln.State, +ys: Gs(), +ds2: Bs.Dos(), +s2: Ln.State, h: Bs.Reached(z, ds1, s1), g: Bs.Goes(ds1, z, s1, ys, ds2, s2)) -> Bs.Reached(z, ds2, s2):
  (+xs, h) = h
  (After(xs, ys), then(Bs.Steps(z), z, Bs.Start(), xs, ds1, s1, ys, ds2, s2, h, g))

# The next place
# --------------

def ask(+z: X.Fixed, +b: Ln.Buf, +req: U32, +ds: Bs.Dos(), +s: Ln.State, +x: Maybe<&2, Nat>, d: B.Driver.gives(X.Fixed.driver(z), x), h: Bs.Reached(z, Con{Ln.Do.ask{b, req}, ds}, s)) -> Bs.Reached(z, ds, Bs.Answered(z, b, req, s, x)):
  reach(z, Con{Ln.Do.ask{b, req}, ds}, s, [x], ds, Bs.Answered(z, b, req, s, x), h, Inr{(x, (Nil{}, (({==}, d), none(ds, z, Bs.Answered(z, b, req, s, x)))))})

def less.stop(+z: X.Fixed, +k: U32, +ds: Bs.Dos(), +s: Ln.State, e: {U32.is_lt(Ln.State.ans(s), k) == True{} : Bool}, h: Bs.Reached(z, Con{Ln.Do.less{k, True{}}, ds}, s)) -> Bs.Reached(z, Nil{}, s):
  reach(z, Con{Ln.Do.less{k, True{}}, ds}, s, Nil{}, Nil{}, s, h, Inr{Inl{((e, {==}), ({==}, ({==}, {==})))}})

def less.goes(+z: X.Fixed, +k: U32, +q: Bool, +ds: Bs.Dos(), +s: Ln.State, e: {U32.is_lt(Ln.State.ans(s), k) == False{} : Bool}, h: Bs.Reached(z, Con{Ln.Do.less{k, q}, ds}, s)) -> Bs.Reached(z, ds, s):
  reach(z, Con{Ln.Do.less{k, q}, ds}, s, Nil{}, ds, s, h, Inr{Inr{(e, none(ds, z, s))}})

def set(+z: X.Fixed, +i: Nat, +x: Cd.Ref, +ds: Bs.Dos(), +s: Ln.State, h: Bs.Reached(z, Con{Ln.Do.set{i, x}, ds}, s)) -> Bs.Reached(z, ds, Ln.State.put(s, i, Re.Lo(Bs.Nums(z), x), Re.Hi(Bs.Nums(z), x))):
  +s2 = {Ln.State.put(s, i, Re.Lo(Bs.Nums(z), x), Re.Hi(Bs.Nums(z), x)) : Ln.State}
  reach(z, Con{Ln.Do.set{i, x}, ds}, s, Nil{}, ds, s2, h, Inr{none(ds, z, s2)})

def said(+z: X.Fixed, +i: Nat, +ds: Bs.Dos(), +s: Ln.State, h: Bs.Reached(z, Con{Ln.Do.said{i}, ds}, s)) -> Bs.Reached(z, ds, Ln.State.put(s, i, Ln.State.ans(s), 0)):
  +s2 = {Ln.State.put(s, i, Ln.State.ans(s), 0) : Ln.State}
  reach(z, Con{Ln.Do.said{i}, ds}, s, Nil{}, ds, s2, h, Inr{none(ds, z, s2)})
