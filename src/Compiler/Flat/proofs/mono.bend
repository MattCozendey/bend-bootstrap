# flat: the count of bytes.bend is monotone
# =========================================
#
# When less is known of the environment, or its values take more bytes, then a slim code does
# not take fewer bytes. So each case of the main proof (load.bend) needs only the worst
# environment.

import Base
import ../../shared/wasm/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Naive/proofs/lin.bend as Li
import ./asks.bend as A
import ./bytes.bend as By

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Ok(b: Bool) -> Data:
  {b == True{} : Bool}

# The order
# ---------

# a value that is known as x costs no more than one that is known as y. A list that the block
# made is below one that it did not make when its parts are below what that one gives
def Below(x: By.Know, y: By.Know, +big: Bool) -> Data:
  match x y:
    case By.Know.at{v} By.Know.at{w}:
      Le(v, w)
    case By.Know.list{a, b} By.Know.at{w}:
      K.P2(Le(By.Two(big, 2n, 6n), w), K.P2(Below(a, By.Know.head(big), big), Below(b, By.Know.tail(), big)))
    case By.Know.lab{} By.Know.at{w}:
      Le(7n, w)
    case By.Know.nil{} By.Know.at{w}:
      Le(7n, w)
    case By.Know.imm{} By.Know.at{w}:
      Le(8n, w)
    case By.Know.list{a, b} By.Know.list{c, d}:
      K.P2(Below(a, c, big), Below(b, d, big))
    case By.Know.lab{} By.Know.lab{}:
      Ok(True{})
    case By.Know.nil{} By.Know.nil{}:
      Ok(True{})
    case By.Know.imm{} By.Know.imm{}:
      Ok(True{})
    case _ _:
      Ok(False{})

def All(xs: List<&2, By.Know>, ys: List<&2, By.Know>, +big: Bool) -> Data:
  match xs ys:
    case Nil{} Nil{}:
      Ok(True{})
    case Con{x, r} Con{y, s}:
      K.P2(Below(x, y, big), All(r, s, big))
    case _ _:
      Ok(False{})

def bytes.le(x: By.Know, y: By.Know, +big: Bool, h: Below(x, y, big)) -> Le(By.Know.bytes(x, big), By.Know.bytes(y, big)):
  match x y:
    case By.Know.at{+v} By.Know.at{+w}:
      h
    case By.Know.at{+v} By.Know.list{+c, +d}:
      K.ff(Le(By.Know.bytes(By.Know.at{v}, big), By.Know.bytes(By.Know.list{c, d}, big)), h)
    case By.Know.at{+v} By.Know.lab{}:
      K.ff(Le(By.Know.bytes(By.Know.at{v}, big), By.Know.bytes(By.Know.lab{}, big)), h)
    case By.Know.at{+v} By.Know.nil{}:
      K.ff(Le(By.Know.bytes(By.Know.at{v}, big), By.Know.bytes(By.Know.nil{}, big)), h)
    case By.Know.at{+v} By.Know.imm{}:
      K.ff(Le(By.Know.bytes(By.Know.at{v}, big), By.Know.bytes(By.Know.imm{}, big)), h)
    case By.Know.list{+a, +b} By.Know.at{+w}:
      K.p2.fst(Le(By.Two(big, 2n, 6n), w), K.P2(Below(a, By.Know.head(big), big), Below(b, By.Know.tail(), big)), h)
    case By.Know.list{+a, +b} By.Know.list{+c, +d}:
      K.le.refl(By.Two(big, 2n, 6n))
    case By.Know.list{+a, +b} By.Know.lab{}:
      K.ff(Le(By.Know.bytes(By.Know.list{a, b}, big), By.Know.bytes(By.Know.lab{}, big)), h)
    case By.Know.list{+a, +b} By.Know.nil{}:
      K.ff(Le(By.Know.bytes(By.Know.list{a, b}, big), By.Know.bytes(By.Know.nil{}, big)), h)
    case By.Know.list{+a, +b} By.Know.imm{}:
      K.ff(Le(By.Know.bytes(By.Know.list{a, b}, big), By.Know.bytes(By.Know.imm{}, big)), h)
    case By.Know.lab{} By.Know.at{+w}:
      h
    case By.Know.lab{} By.Know.list{+c, +d}:
      K.ff(Le(By.Know.bytes(By.Know.lab{}, big), By.Know.bytes(By.Know.list{c, d}, big)), h)
    case By.Know.lab{} By.Know.lab{}:
      {==}
    case By.Know.lab{} By.Know.nil{}:
      K.ff(Le(By.Know.bytes(By.Know.lab{}, big), By.Know.bytes(By.Know.nil{}, big)), h)
    case By.Know.lab{} By.Know.imm{}:
      K.ff(Le(By.Know.bytes(By.Know.lab{}, big), By.Know.bytes(By.Know.imm{}, big)), h)
    case By.Know.nil{} By.Know.at{+w}:
      h
    case By.Know.nil{} By.Know.list{+c, +d}:
      K.ff(Le(By.Know.bytes(By.Know.nil{}, big), By.Know.bytes(By.Know.list{c, d}, big)), h)
    case By.Know.nil{} By.Know.lab{}:
      K.ff(Le(By.Know.bytes(By.Know.nil{}, big), By.Know.bytes(By.Know.lab{}, big)), h)
    case By.Know.nil{} By.Know.nil{}:
      {==}
    case By.Know.nil{} By.Know.imm{}:
      K.ff(Le(By.Know.bytes(By.Know.nil{}, big), By.Know.bytes(By.Know.imm{}, big)), h)
    case By.Know.imm{} By.Know.at{+w}:
      h
    case By.Know.imm{} By.Know.list{+c, +d}:
      K.ff(Le(By.Know.bytes(By.Know.imm{}, big), By.Know.bytes(By.Know.list{c, d}, big)), h)
    case By.Know.imm{} By.Know.lab{}:
      K.ff(Le(By.Know.bytes(By.Know.imm{}, big), By.Know.bytes(By.Know.lab{}, big)), h)
    case By.Know.imm{} By.Know.nil{}:
      K.ff(Le(By.Know.bytes(By.Know.imm{}, big), By.Know.bytes(By.Know.nil{}, big)), h)
    case By.Know.imm{} By.Know.imm{}:
      {==}

def refl(x: By.Know, +big: Bool) -> Below(x, x, big):
  match x:
    case By.Know.at{+w}:
      K.le.refl(w)
    case By.Know.list{+a, +b}:
      (refl(a, big), refl(b, big))
    case By.Know.lab{}:
      {==}
    case By.Know.nil{}:
      {==}
    case By.Know.imm{}:
      {==}

def all.refl(xs: List<&2, By.Know>, +big: Bool) -> All(xs, xs, big):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      (refl(x, big), all.refl(rest, big))

def Opt(a: Maybe<&2, By.Know>, b: Maybe<&2, By.Know>, +big: Bool) -> Data:
  match a b:
    case Some{x} Some{y}:
      Below(x, y, big)
    case None{} None{}:
      Ok(True{})
    case _ _:
      Ok(False{})

def or.le(a: Maybe<&2, By.Know>, b: Maybe<&2, By.Know>, -big: Bool, h: Opt(a, b, big)) -> Below(By.Know.or(a), By.Know.or(b), big):
  match a b:
    case Some{_} Some{_}:
      h
    case None{} None{}:
      {==}
    case Some{+x} None{}:
      K.ff(Below(x, By.Know.imm{}, big), h)
    case None{} Some{+y}:
      K.ff(Below(By.Know.imm{}, y, big), h)

def get.le(xs: List<&2, By.Know>, ys: List<&2, By.Know>, i: Nat, -big: Bool, h: All(xs, ys, big)) -> Opt(List.get(&2, By.Know, xs, i), List.get(&2, By.Know, ys, i), big):
  match xs ys i:
    case Nil{} Nil{} _:
      {==}
    case Con{+x, +r} Con{+y, +s} 0n:
      K.p2.fst(Below(x, y, big), All(r, s, big), h)
    case Con{+x, +r} Con{+y, +s} 1n+(+p):
      get.le(r, s, p, big, K.p2.snd(Below(x, y, big), All(r, s, big), h))
    case Nil{} Con{+y, +s} +i0:
      K.ff(Opt(List.get(&2, By.Know, Nil{}, i0), List.get(&2, By.Know, Con{y, s}, i0), big), h)
    case Con{+x, +r} Nil{} +i0:
      K.ff(Opt(List.get(&2, By.Know, Con{x, r}, i0), List.get(&2, By.Know, Nil{}, i0), big), h)

# what is known of an atom
def know.le(a: Cd.Atom, +e: List<&2, By.Know>, +f: List<&2, By.Know>, -big: Bool, h: All(e, f, big)) -> Below(By.Atom.know(a, e), By.Atom.know(a, f), big):
  match a:
    case Cd.Atom.loc{+i}:
      or.le(List.get(&2, By.Know, e, i), List.get(&2, By.Know, f, i), big, get.le(e, f, i, big, h))
    case Cd.Atom.lab{_}:
      {==}
    case Cd.Atom.nil{}:
      {==}
    case Cd.Atom.rfl{}:
      {==}
    case Cd.Atom.opq{}:
      {==}
    case Cd.Atom.glo{_}:
      {==}
    case Cd.Atom.bad{}:
      {==}

def atoms.le(as: List<&2, Cd.Atom>, +e: List<&2, By.Know>, +f: List<&2, By.Know>, -big: Bool, +h: All(e, f, big)) -> All(By.Atoms.know(as, e), By.Atoms.know(as, f), big):
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      (know.le(a, e, f, big, h), atoms.le(rest, e, f, big, h))

def with.le(e: List<&2, By.Know>, f: List<&2, By.Know>, +xs: List<&2, By.Know>, +ys: List<&2, By.Know>, -big: Bool, h: All(e, f, big), g: All(xs, ys, big)) -> All(By.Env.with(e, xs), By.Env.with(f, ys), big):
  match e f:
    case Nil{} Nil{}:
      g
    case Con{_, +r} Con{_, +s}:
      (x, y) = h
      (x, with.le(r, s, xs, ys, big, y, g))
    case Nil{} Con{+y, +s}:
      K.ff(All(By.Env.with(Nil{}, xs), By.Env.with(Con{y, s}, ys), big), h)
    case Con{+x, +r} Nil{}:
      K.ff(All(By.Env.with(Con{x, r}, xs), By.Env.with(Nil{}, ys), big), h)

# Captured values
# ---------------

# a captured value takes 6 to 8 bytes
def cap.le(v: Nat, w: Nat, h: Le(v, w)) -> Le(By.Cap.bytes(v), By.Cap.bytes(w)):
  match v w:
    case 0n 0n:
      {==}
    case 0n 1n:
      {==}
    case 0n 2n:
      {==}
    case 0n 3n:
      {==}
    case 0n 4n:
      {==}
    case 0n 5n:
      {==}
    case 0n 6n:
      {==}
    case 0n 7n:
      {==}
    case 0n 8n:
      {==}
    case 0n 9n+_:
      {==}
    case 1n 0n:
      K.ff(Le(By.Cap.bytes(1n), By.Cap.bytes(0n)), h)
    case 1n 1n:
      {==}
    case 1n 2n:
      {==}
    case 1n 3n:
      {==}
    case 1n 4n:
      {==}
    case 1n 5n:
      {==}
    case 1n 6n:
      {==}
    case 1n 7n:
      {==}
    case 1n 8n:
      {==}
    case 1n 9n+_:
      {==}
    case 2n 0n:
      K.ff(Le(By.Cap.bytes(2n), By.Cap.bytes(0n)), h)
    case 2n 1n:
      K.ff(Le(By.Cap.bytes(2n), By.Cap.bytes(1n)), h)
    case 2n 2n:
      {==}
    case 2n 3n:
      {==}
    case 2n 4n:
      {==}
    case 2n 5n:
      {==}
    case 2n 6n:
      {==}
    case 2n 7n:
      {==}
    case 2n 8n:
      {==}
    case 2n 9n+_:
      {==}
    case 3n 0n:
      K.ff(Le(By.Cap.bytes(3n), By.Cap.bytes(0n)), h)
    case 3n 1n:
      K.ff(Le(By.Cap.bytes(3n), By.Cap.bytes(1n)), h)
    case 3n 2n:
      K.ff(Le(By.Cap.bytes(3n), By.Cap.bytes(2n)), h)
    case 3n 3n:
      {==}
    case 3n 4n:
      {==}
    case 3n 5n:
      {==}
    case 3n 6n:
      {==}
    case 3n 7n:
      {==}
    case 3n 8n:
      {==}
    case 3n 9n+_:
      {==}
    case 4n 0n:
      K.ff(Le(By.Cap.bytes(4n), By.Cap.bytes(0n)), h)
    case 4n 1n:
      K.ff(Le(By.Cap.bytes(4n), By.Cap.bytes(1n)), h)
    case 4n 2n:
      K.ff(Le(By.Cap.bytes(4n), By.Cap.bytes(2n)), h)
    case 4n 3n:
      K.ff(Le(By.Cap.bytes(4n), By.Cap.bytes(3n)), h)
    case 4n 4n:
      {==}
    case 4n 5n:
      {==}
    case 4n 6n:
      {==}
    case 4n 7n:
      {==}
    case 4n 8n:
      {==}
    case 4n 9n+_:
      {==}
    case 5n 0n:
      K.ff(Le(By.Cap.bytes(5n), By.Cap.bytes(0n)), h)
    case 5n 1n:
      K.ff(Le(By.Cap.bytes(5n), By.Cap.bytes(1n)), h)
    case 5n 2n:
      K.ff(Le(By.Cap.bytes(5n), By.Cap.bytes(2n)), h)
    case 5n 3n:
      K.ff(Le(By.Cap.bytes(5n), By.Cap.bytes(3n)), h)
    case 5n 4n:
      K.ff(Le(By.Cap.bytes(5n), By.Cap.bytes(4n)), h)
    case 5n 5n:
      {==}
    case 5n 6n:
      {==}
    case 5n 7n:
      {==}
    case 5n 8n:
      {==}
    case 5n 9n+_:
      {==}
    case 6n 0n:
      K.ff(Le(By.Cap.bytes(6n), By.Cap.bytes(0n)), h)
    case 6n 1n:
      K.ff(Le(By.Cap.bytes(6n), By.Cap.bytes(1n)), h)
    case 6n 2n:
      K.ff(Le(By.Cap.bytes(6n), By.Cap.bytes(2n)), h)
    case 6n 3n:
      K.ff(Le(By.Cap.bytes(6n), By.Cap.bytes(3n)), h)
    case 6n 4n:
      K.ff(Le(By.Cap.bytes(6n), By.Cap.bytes(4n)), h)
    case 6n 5n:
      K.ff(Le(By.Cap.bytes(6n), By.Cap.bytes(5n)), h)
    case 6n 6n:
      {==}
    case 6n 7n:
      {==}
    case 6n 8n:
      {==}
    case 6n 9n+_:
      {==}
    case 7n 0n:
      K.ff(Le(By.Cap.bytes(7n), By.Cap.bytes(0n)), h)
    case 7n 1n:
      K.ff(Le(By.Cap.bytes(7n), By.Cap.bytes(1n)), h)
    case 7n 2n:
      K.ff(Le(By.Cap.bytes(7n), By.Cap.bytes(2n)), h)
    case 7n 3n:
      K.ff(Le(By.Cap.bytes(7n), By.Cap.bytes(3n)), h)
    case 7n 4n:
      K.ff(Le(By.Cap.bytes(7n), By.Cap.bytes(4n)), h)
    case 7n 5n:
      K.ff(Le(By.Cap.bytes(7n), By.Cap.bytes(5n)), h)
    case 7n 6n:
      K.ff(Le(By.Cap.bytes(7n), By.Cap.bytes(6n)), h)
    case 7n 7n:
      {==}
    case 7n 8n:
      {==}
    case 7n 9n+_:
      {==}
    case 8n 0n:
      K.ff(Le(By.Cap.bytes(8n), By.Cap.bytes(0n)), h)
    case 8n 1n:
      K.ff(Le(By.Cap.bytes(8n), By.Cap.bytes(1n)), h)
    case 8n 2n:
      K.ff(Le(By.Cap.bytes(8n), By.Cap.bytes(2n)), h)
    case 8n 3n:
      K.ff(Le(By.Cap.bytes(8n), By.Cap.bytes(3n)), h)
    case 8n 4n:
      K.ff(Le(By.Cap.bytes(8n), By.Cap.bytes(4n)), h)
    case 8n 5n:
      K.ff(Le(By.Cap.bytes(8n), By.Cap.bytes(5n)), h)
    case 8n 6n:
      K.ff(Le(By.Cap.bytes(8n), By.Cap.bytes(6n)), h)
    case 8n 7n:
      K.ff(Le(By.Cap.bytes(8n), By.Cap.bytes(7n)), h)
    case 8n 8n:
      {==}
    case 8n 9n+_:
      {==}
    case 9n+(+p) 0n:
      K.ff(Le(By.Cap.bytes(9n+p), By.Cap.bytes(0n)), h)
    case 9n+(+p) 1n:
      K.ff(Le(By.Cap.bytes(9n+p), By.Cap.bytes(1n)), h)
    case 9n+(+p) 2n:
      K.ff(Le(By.Cap.bytes(9n+p), By.Cap.bytes(2n)), h)
    case 9n+(+p) 3n:
      K.ff(Le(By.Cap.bytes(9n+p), By.Cap.bytes(3n)), h)
    case 9n+(+p) 4n:
      K.ff(Le(By.Cap.bytes(9n+p), By.Cap.bytes(4n)), h)
    case 9n+(+p) 5n:
      K.ff(Le(By.Cap.bytes(9n+p), By.Cap.bytes(5n)), h)
    case 9n+(+p) 6n:
      K.ff(Le(By.Cap.bytes(9n+p), By.Cap.bytes(6n)), h)
    case 9n+(+p) 7n:
      K.ff(Le(By.Cap.bytes(9n+p), By.Cap.bytes(7n)), h)
    case 9n+_ 8n:
      {==}
    case 9n+_ 9n+_:
      {==}

def cap.six(w: Nat) -> Le(6n, By.Cap.bytes(w)):
  match w:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n+_:
      {==}

def cap.seven(w: Nat, h: Le(7n, w)) -> Le(7n, By.Cap.bytes(w)):
  match w:
    case 0n:
      K.ff(Le(7n, By.Cap.bytes(0n)), h)
    case 1n:
      K.ff(Le(7n, By.Cap.bytes(1n)), h)
    case 2n:
      K.ff(Le(7n, By.Cap.bytes(2n)), h)
    case 3n:
      K.ff(Le(7n, By.Cap.bytes(3n)), h)
    case 4n:
      K.ff(Le(7n, By.Cap.bytes(4n)), h)
    case 5n:
      K.ff(Le(7n, By.Cap.bytes(5n)), h)
    case 6n:
      K.ff(Le(7n, By.Cap.bytes(6n)), h)
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n+_:
      {==}

def cap.eight(w: Nat, h: Le(8n, w)) -> Le(8n, By.Cap.bytes(w)):
  match w:
    case 0n:
      K.ff(Le(8n, By.Cap.bytes(0n)), h)
    case 1n:
      K.ff(Le(8n, By.Cap.bytes(1n)), h)
    case 2n:
      K.ff(Le(8n, By.Cap.bytes(2n)), h)
    case 3n:
      K.ff(Le(8n, By.Cap.bytes(3n)), h)
    case 4n:
      K.ff(Le(8n, By.Cap.bytes(4n)), h)
    case 5n:
      K.ff(Le(8n, By.Cap.bytes(5n)), h)
    case 6n:
      K.ff(Le(8n, By.Cap.bytes(6n)), h)
    case 7n:
      K.ff(Le(8n, By.Cap.bytes(7n)), h)
    case 8n:
      {==}
    case 9n+_:
      {==}

# what a block knows of the values that it captures
def caps.le(xs: List<&2, By.Know>, ys: List<&2, By.Know>, +us: List<&2, By.Know>, +vs: List<&2, By.Know>, -big: Bool, -big2: Bool, h: All(xs, ys, big), g: All(us, vs, big2)) -> All(By.Caps.know(xs, us), By.Caps.know(ys, vs), big2):
  match xs ys:
    case Nil{} Nil{}:
      g
    case Con{By.Know.at{+v}, +r} Con{By.Know.at{+w}, +s}:
      (e, z) = h
      (cap.le(v, w, e), caps.le(r, s, us, vs, big, big2, z, g))
    case Con{By.Know.at{+v}, +r} Con{By.Know.list{+c, +d}, +s}:
      K.ff(All(By.Caps.know(Con{By.Know.at{v}, r}, us), By.Caps.know(Con{By.Know.list{c, d}, s}, vs), big2), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.at{+v}, +r} Con{By.Know.lab{}, +s}:
      K.ff(All(By.Caps.know(Con{By.Know.at{v}, r}, us), By.Caps.know(Con{By.Know.lab{}, s}, vs), big2), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.at{+v}, +r} Con{By.Know.nil{}, +s}:
      K.ff(All(By.Caps.know(Con{By.Know.at{v}, r}, us), By.Caps.know(Con{By.Know.nil{}, s}, vs), big2), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.at{+v}, +r} Con{By.Know.imm{}, +s}:
      K.ff(All(By.Caps.know(Con{By.Know.at{v}, r}, us), By.Caps.know(Con{By.Know.imm{}, s}, vs), big2), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.list{+a, +b}, +r} Con{By.Know.at{+w}, +s}:
      (_, z) = h
      (cap.six(w), caps.le(r, s, us, vs, big, big2, z, g))
    case Con{By.Know.list{+a, +b}, +r} Con{By.Know.list{+c, +d}, +s}:
      (_, z) = h
      ({==}, caps.le(r, s, us, vs, big, big2, z, g))
    case Con{By.Know.list{+a, +b}, +r} Con{By.Know.lab{}, +s}:
      K.ff(All(By.Caps.know(Con{By.Know.list{a, b}, r}, us), By.Caps.know(Con{By.Know.lab{}, s}, vs), big2), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.list{+a, +b}, +r} Con{By.Know.nil{}, +s}:
      K.ff(All(By.Caps.know(Con{By.Know.list{a, b}, r}, us), By.Caps.know(Con{By.Know.nil{}, s}, vs), big2), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.list{+a, +b}, +r} Con{By.Know.imm{}, +s}:
      K.ff(All(By.Caps.know(Con{By.Know.list{a, b}, r}, us), By.Caps.know(Con{By.Know.imm{}, s}, vs), big2), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.lab{}, +r} Con{By.Know.at{+w}, +s}:
      (e, z) = h
      (cap.seven(w, e), caps.le(r, s, us, vs, big, big2, z, g))
    case Con{By.Know.lab{}, +r} Con{By.Know.list{+c, +d}, +s}:
      K.ff(All(By.Caps.know(Con{By.Know.lab{}, r}, us), By.Caps.know(Con{By.Know.list{c, d}, s}, vs), big2), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.lab{}, +r} Con{By.Know.lab{}, +s}:
      (_, z) = h
      ({==}, caps.le(r, s, us, vs, big, big2, z, g))
    case Con{By.Know.lab{}, +r} Con{By.Know.nil{}, +s}:
      K.ff(All(By.Caps.know(Con{By.Know.lab{}, r}, us), By.Caps.know(Con{By.Know.nil{}, s}, vs), big2), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.lab{}, +r} Con{By.Know.imm{}, +s}:
      K.ff(All(By.Caps.know(Con{By.Know.lab{}, r}, us), By.Caps.know(Con{By.Know.imm{}, s}, vs), big2), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.nil{}, +r} Con{By.Know.at{+w}, +s}:
      (e, z) = h
      (cap.seven(w, e), caps.le(r, s, us, vs, big, big2, z, g))
    case Con{By.Know.nil{}, +r} Con{By.Know.list{+c, +d}, +s}:
      K.ff(All(By.Caps.know(Con{By.Know.nil{}, r}, us), By.Caps.know(Con{By.Know.list{c, d}, s}, vs), big2), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.nil{}, +r} Con{By.Know.lab{}, +s}:
      K.ff(All(By.Caps.know(Con{By.Know.nil{}, r}, us), By.Caps.know(Con{By.Know.lab{}, s}, vs), big2), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.nil{}, +r} Con{By.Know.nil{}, +s}:
      (_, z) = h
      ({==}, caps.le(r, s, us, vs, big, big2, z, g))
    case Con{By.Know.nil{}, +r} Con{By.Know.imm{}, +s}:
      K.ff(All(By.Caps.know(Con{By.Know.nil{}, r}, us), By.Caps.know(Con{By.Know.imm{}, s}, vs), big2), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.imm{}, +r} Con{By.Know.at{+w}, +s}:
      (e, z) = h
      (cap.eight(w, e), caps.le(r, s, us, vs, big, big2, z, g))
    case Con{By.Know.imm{}, +r} Con{By.Know.list{+c, +d}, +s}:
      K.ff(All(By.Caps.know(Con{By.Know.imm{}, r}, us), By.Caps.know(Con{By.Know.list{c, d}, s}, vs), big2), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.imm{}, +r} Con{By.Know.lab{}, +s}:
      K.ff(All(By.Caps.know(Con{By.Know.imm{}, r}, us), By.Caps.know(Con{By.Know.lab{}, s}, vs), big2), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.imm{}, +r} Con{By.Know.nil{}, +s}:
      K.ff(All(By.Caps.know(Con{By.Know.imm{}, r}, us), By.Caps.know(Con{By.Know.nil{}, s}, vs), big2), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.imm{}, +r} Con{By.Know.imm{}, +s}:
      (_, z) = h
      ({==}, caps.le(r, s, us, vs, big, big2, z, g))
    case Nil{} Con{+y, +s}:
      K.ff(All(By.Caps.know(Nil{}, us), By.Caps.know(Con{y, s}, vs), big2), h)
    case Con{+x, +r} Nil{}:
      K.ff(All(By.Caps.know(Con{x, r}, us), By.Caps.know(Nil{}, vs), big2), h)

def cell.nine(big: Bool) -> Le(By.Two(big, 9n, 20n), Nat.add(By.Two(big, 7n, 14n), By.Two(big, 2n, 6n))):
  match big:
    case False{}:
      {==}
    case True{}:
      {==}

# the bytes that put them into the cell
def caps.bytes(xs: List<&2, By.Know>, ys: List<&2, By.Know>, +big: Bool, h: All(xs, ys, big)) -> Le(By.Caps.bytes(xs, big), By.Caps.bytes(ys, big)):
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Con{By.Know.at{+v}, +r} Con{By.Know.at{+w}, +s}:
      (e, z) = h
      +t = By.Two(big, 7n, 14n)
      Li.lin([v, w, By.Caps.bytes(r, big), By.Caps.bytes(s, big), t], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}, {==}, (e, (caps.bytes(r, s, big, z), {==})))
    case Con{By.Know.at{+v}, +r} Con{By.Know.list{+c, +d}, +s}:
      K.ff(Le(By.Caps.bytes(Con{By.Know.at{v}, r}, big), By.Caps.bytes(Con{By.Know.list{c, d}, s}, big)), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.at{+v}, +r} Con{By.Know.lab{}, +s}:
      K.ff(Le(By.Caps.bytes(Con{By.Know.at{v}, r}, big), By.Caps.bytes(Con{By.Know.lab{}, s}, big)), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.at{+v}, +r} Con{By.Know.nil{}, +s}:
      K.ff(Le(By.Caps.bytes(Con{By.Know.at{v}, r}, big), By.Caps.bytes(Con{By.Know.nil{}, s}, big)), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.at{+v}, +r} Con{By.Know.imm{}, +s}:
      K.ff(Le(By.Caps.bytes(Con{By.Know.at{v}, r}, big), By.Caps.bytes(Con{By.Know.imm{}, s}, big)), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.list{+a, +b}, +r} Con{By.Know.at{+w}, +s}:
      (e, z) = h
      (e1, _) = e
      +t = By.Two(big, 7n, 14n)
      Li.lin([By.Two(big, 9n, 20n), t, By.Two(big, 2n, 6n), w, By.Caps.bytes(r, big), By.Caps.bytes(s, big)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{5n}}}, {==}, (cell.nine(big), (e1, (caps.bytes(r, s, big, z), {==}))))
    case Con{By.Know.list{+a, +b}, +r} Con{By.Know.list{+c, +d}, +s}:
      (_, z) = h
      +t = By.Two(big, 9n, 20n)
      Li.lin([By.Caps.bytes(r, big), By.Caps.bytes(s, big), t], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}, {==}, (caps.bytes(r, s, big, z), {==}))
    case Con{By.Know.list{+a, +b}, +r} Con{By.Know.lab{}, +s}:
      K.ff(Le(By.Caps.bytes(Con{By.Know.list{a, b}, r}, big), By.Caps.bytes(Con{By.Know.lab{}, s}, big)), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.list{+a, +b}, +r} Con{By.Know.nil{}, +s}:
      K.ff(Le(By.Caps.bytes(Con{By.Know.list{a, b}, r}, big), By.Caps.bytes(Con{By.Know.nil{}, s}, big)), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.list{+a, +b}, +r} Con{By.Know.imm{}, +s}:
      K.ff(Le(By.Caps.bytes(Con{By.Know.list{a, b}, r}, big), By.Caps.bytes(Con{By.Know.imm{}, s}, big)), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.lab{}, +r} Con{By.Know.at{+w}, +s}:
      (_, z) = h
      +t = By.Two(big, 7n, 14n)
      Li.lin([By.Caps.bytes(r, big), By.Caps.bytes(s, big), t, w], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}, {==}, (caps.bytes(r, s, big, z), {==}))
    case Con{By.Know.lab{}, +r} Con{By.Know.list{+c, +d}, +s}:
      K.ff(Le(By.Caps.bytes(Con{By.Know.lab{}, r}, big), By.Caps.bytes(Con{By.Know.list{c, d}, s}, big)), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.lab{}, +r} Con{By.Know.lab{}, +s}:
      (_, z) = h
      caps.bytes(r, s, big, z)
    case Con{By.Know.lab{}, +r} Con{By.Know.nil{}, +s}:
      K.ff(Le(By.Caps.bytes(Con{By.Know.lab{}, r}, big), By.Caps.bytes(Con{By.Know.nil{}, s}, big)), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.lab{}, +r} Con{By.Know.imm{}, +s}:
      K.ff(Le(By.Caps.bytes(Con{By.Know.lab{}, r}, big), By.Caps.bytes(Con{By.Know.imm{}, s}, big)), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.nil{}, +r} Con{By.Know.at{+w}, +s}:
      (_, z) = h
      +t = By.Two(big, 7n, 14n)
      Li.lin([By.Caps.bytes(r, big), By.Caps.bytes(s, big), t, w], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}, {==}, (caps.bytes(r, s, big, z), {==}))
    case Con{By.Know.nil{}, +r} Con{By.Know.list{+c, +d}, +s}:
      K.ff(Le(By.Caps.bytes(Con{By.Know.nil{}, r}, big), By.Caps.bytes(Con{By.Know.list{c, d}, s}, big)), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.nil{}, +r} Con{By.Know.lab{}, +s}:
      K.ff(Le(By.Caps.bytes(Con{By.Know.nil{}, r}, big), By.Caps.bytes(Con{By.Know.lab{}, s}, big)), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.nil{}, +r} Con{By.Know.nil{}, +s}:
      (_, z) = h
      caps.bytes(r, s, big, z)
    case Con{By.Know.nil{}, +r} Con{By.Know.imm{}, +s}:
      K.ff(Le(By.Caps.bytes(Con{By.Know.nil{}, r}, big), By.Caps.bytes(Con{By.Know.imm{}, s}, big)), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.imm{}, +r} Con{By.Know.at{+w}, +s}:
      (_, z) = h
      +t = By.Two(big, 7n, 14n)
      Li.lin([By.Caps.bytes(r, big), By.Caps.bytes(s, big), t, w], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}, {==}, (caps.bytes(r, s, big, z), {==}))
    case Con{By.Know.imm{}, +r} Con{By.Know.list{+c, +d}, +s}:
      K.ff(Le(By.Caps.bytes(Con{By.Know.imm{}, r}, big), By.Caps.bytes(Con{By.Know.list{c, d}, s}, big)), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.imm{}, +r} Con{By.Know.lab{}, +s}:
      K.ff(Le(By.Caps.bytes(Con{By.Know.imm{}, r}, big), By.Caps.bytes(Con{By.Know.lab{}, s}, big)), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.imm{}, +r} Con{By.Know.nil{}, +s}:
      K.ff(Le(By.Caps.bytes(Con{By.Know.imm{}, r}, big), By.Caps.bytes(Con{By.Know.nil{}, s}, big)), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.imm{}, +r} Con{By.Know.imm{}, +s}:
      (_, z) = h
      caps.bytes(r, s, big, z)
    case Nil{} Con{+y, +s}:
      K.ff(Le(0n, By.Caps.bytes(Con{y, s}, big)), h)
    case Con{+x, +r} Nil{}:
      K.ff(Le(By.Caps.bytes(Con{x, r}, big), 0n), h)

# Pending cells
# -------------

def L(big: Bool) -> Nat:
  By.Two(big, 4n, 7n)

def implies(l: Bool, m: Bool) -> Data:
  Ok(Bool.or(Bool.not(l), m))

def late.le(l: Bool, m: Bool, +big: Bool, h: implies(l, m)) -> Le(By.Late(l, big), By.Late(m, big)):
  match l m:
    case False{} +m0:
      K.le.of_zero(By.Late(m0, big))
    case True{} True{}:
      K.le.refl(L(big))
    case True{} False{}:
      K.ff(Le(By.Late(True{}, big), By.Late(False{}, big)), h)

def fill.le(l: Bool, m: Bool, +big: Bool, h: implies(l, m)) -> Le(By.Fill(l, big), By.Fill(m, big)):
  match l m:
    case False{} +m0:
      K.le.of_zero(By.Fill(m0, big))
    case True{} True{}:
      K.le.refl(By.Fill(True{}, big))
    case True{} False{}:
      K.ff(Le(By.Fill(True{}, big), By.Fill(False{}, big)), h)

# a list taken apart with pending cells, or with none. s: how often the rest pays for them
def open.late(x: By.Know, big: Bool, +c: Cd.Code, +e: List<&2, By.Know>, +k: Nat, +s: Nat,
  ih: @+a: By.Know -> @+b: By.Know -> Le(By.Code.bytes(c, big, By.Env.with(e, [a, b]), k, True{}), Nat.add(By.Code.bytes(c, big, By.Env.with(e, [a, b]), k, False{}), Nat.mul(L(big), s)))) ->
  Le(By.Open.bytes(x, big, True{}, x => y => l => By.Code.bytes(c, big, By.Env.with(e, [x, y]), k, l)), Nat.add(By.Open.bytes(x, big, False{}, x => y => l => By.Code.bytes(c, big, By.Env.with(e, [x, y]), k, l)), Nat.mul(L(big), Nat.max(1n, s)))):
  match x big:
    case By.Know.at{+w} False{}:
      +w0 = By.Know.bytes(By.Know.at{w}, False{})
      Li.lin([Nat.max(1n, s), Nat.double(w0), By.Code.bytes(c, False{}, By.Env.with(e, [By.Know.head(False{}), By.Know.tail()]), k, False{})], [Li.Hy{4n, Li.Ex.k{1n}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, {==}, (A.max.l(1n, s), {==}))
    case By.Know.list{+a, +b} False{}:
      Li.lin([By.Code.bytes(c, False{}, By.Env.with(e, [a, b]), k, True{}), By.Code.bytes(c, False{}, By.Env.with(e, [a, b]), k, False{}), s, Nat.max(1n, s)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}, Li.Hy{4n, Li.Ex.v{2n}, Li.Ex.v{3n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{3n}}}, {==}, (ih(a, b), (A.max.r(1n, s), {==})))
    case By.Know.lab{} False{}:
      +w0 = By.Know.bytes(By.Know.lab{}, False{})
      Li.lin([Nat.max(1n, s), Nat.double(w0), By.Code.bytes(c, False{}, By.Env.with(e, [By.Know.head(False{}), By.Know.tail()]), k, False{})], [Li.Hy{4n, Li.Ex.k{1n}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, {==}, (A.max.l(1n, s), {==}))
    case By.Know.nil{} False{}:
      +w0 = By.Know.bytes(By.Know.nil{}, False{})
      Li.lin([Nat.max(1n, s), Nat.double(w0), By.Code.bytes(c, False{}, By.Env.with(e, [By.Know.head(False{}), By.Know.tail()]), k, False{})], [Li.Hy{4n, Li.Ex.k{1n}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, {==}, (A.max.l(1n, s), {==}))
    case By.Know.imm{} False{}:
      +w0 = By.Know.bytes(By.Know.imm{}, False{})
      Li.lin([Nat.max(1n, s), Nat.double(w0), By.Code.bytes(c, False{}, By.Env.with(e, [By.Know.head(False{}), By.Know.tail()]), k, False{})], [Li.Hy{4n, Li.Ex.k{1n}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, {==}, (A.max.l(1n, s), {==}))
    case By.Know.at{+w} True{}:
      +w0 = By.Know.bytes(By.Know.at{w}, True{})
      Li.lin([Nat.max(1n, s), Nat.double(w0), By.Code.bytes(c, True{}, By.Env.with(e, [By.Know.head(True{}), By.Know.tail()]), k, False{})], [Li.Hy{7n, Li.Ex.k{1n}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{52n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{52n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.mul{7n, Li.Ex.v{0n}}}, {==}, (A.max.l(1n, s), {==}))
    case By.Know.list{+a, +b} True{}:
      Li.lin([By.Code.bytes(c, True{}, By.Env.with(e, [a, b]), k, True{}), By.Code.bytes(c, True{}, By.Env.with(e, [a, b]), k, False{}), s, Nat.max(1n, s)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{2n}}}}, Li.Hy{7n, Li.Ex.v{2n}, Li.Ex.v{3n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{3n}}}, {==}, (ih(a, b), (A.max.r(1n, s), {==})))
    case By.Know.lab{} True{}:
      +w0 = By.Know.bytes(By.Know.lab{}, True{})
      Li.lin([Nat.max(1n, s), Nat.double(w0), By.Code.bytes(c, True{}, By.Env.with(e, [By.Know.head(True{}), By.Know.tail()]), k, False{})], [Li.Hy{7n, Li.Ex.k{1n}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{52n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{52n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.mul{7n, Li.Ex.v{0n}}}, {==}, (A.max.l(1n, s), {==}))
    case By.Know.nil{} True{}:
      +w0 = By.Know.bytes(By.Know.nil{}, True{})
      Li.lin([Nat.max(1n, s), Nat.double(w0), By.Code.bytes(c, True{}, By.Env.with(e, [By.Know.head(True{}), By.Know.tail()]), k, False{})], [Li.Hy{7n, Li.Ex.k{1n}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{52n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{52n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.mul{7n, Li.Ex.v{0n}}}, {==}, (A.max.l(1n, s), {==}))
    case By.Know.imm{} True{}:
      +w0 = By.Know.bytes(By.Know.imm{}, True{})
      Li.lin([Nat.max(1n, s), Nat.double(w0), By.Code.bytes(c, True{}, By.Env.with(e, [By.Know.head(True{}), By.Know.tail()]), k, False{})], [Li.Hy{7n, Li.Ex.k{1n}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{52n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{52n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.mul{7n, Li.Ex.v{0n}}}, {==}, (A.max.l(1n, s), {==}))

def mat.late(x: By.Know, big: Bool, +h: Nat, +h2: Nat, +m: Nat, +m2: Nat, +s: Nat, +t: Nat, i: Le(h, Nat.add(h2, Nat.mul(L(big), s))), j: Le(m, Nat.add(m2, Nat.mul(L(big), t)))) ->
  Le(By.Mat.bytes(x, big, True{}, h, m), Nat.add(By.Mat.bytes(x, big, False{}, h2, m2), Nat.mul(L(big), 2n+Nat.add(s, t)))):
  match x big:
    case By.Know.at{+w} False{}:
      +w0 = Nat.double(By.Know.bytes(By.Know.at{w}, False{}))
      Li.lin([h, h2, s, m, m2, t, w0], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{4n, Li.Ex.v{5n}}}}], Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}}}, {==}, (i, (j, {==})))
    case By.Know.list{+a, +b} False{}:
      +w0 = Nat.double(By.Know.bytes(By.Know.list{a, b}, False{}))
      Li.lin([h, h2, s, m, m2, t, w0], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{4n, Li.Ex.v{5n}}}}], Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}}}, {==}, (i, (j, {==})))
    case By.Know.lab{} False{}:
      +y = Nat.max(h2, m2)
      A.max.le(h, m, Nat.add(y, Nat.mul(4n, 2n+Nat.add(s, t))),
        Li.lin([h, h2, s, y, t], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{3n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}}}, {==}, (i, (A.max.l(h2, m2), {==}))),
        Li.lin([m, m2, t, y, s], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{3n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{2n}}}}}, {==}, (j, (A.max.r(h2, m2), {==}))))
    case By.Know.nil{} False{}:
      +w0 = Nat.double(By.Know.bytes(By.Know.nil{}, False{}))
      Li.lin([h, h2, s, m, m2, t, w0], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{4n, Li.Ex.v{5n}}}}], Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}}}, {==}, (i, (j, {==})))
    case By.Know.imm{} False{}:
      +w0 = Nat.double(By.Know.bytes(By.Know.imm{}, False{}))
      Li.lin([h, h2, s, m, m2, t, w0], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{4n, Li.Ex.v{5n}}}}], Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}}}, {==}, (i, (j, {==})))
    case By.Know.at{+w} True{}:
      +w0 = Nat.double(By.Know.bytes(By.Know.at{w}, True{}))
      Li.lin([h, h2, s, m, m2, t, w0], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{7n, Li.Ex.v{5n}}}}], Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}}}, Li.Ex.mul{7n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}}}, {==}, (i, (j, {==})))
    case By.Know.list{+a, +b} True{}:
      +w0 = Nat.double(By.Know.bytes(By.Know.list{a, b}, True{}))
      Li.lin([h, h2, s, m, m2, t, w0], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{7n, Li.Ex.v{5n}}}}], Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}}}, Li.Ex.mul{7n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}}}, {==}, (i, (j, {==})))
    case By.Know.lab{} True{}:
      +y = Nat.max(h2, m2)
      A.max.le(h, m, Nat.add(y, Nat.mul(7n, 2n+Nat.add(s, t))),
        Li.lin([h, h2, s, y, t], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{3n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.mul{7n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}}}, {==}, (i, (A.max.l(h2, m2), {==}))),
        Li.lin([m, m2, t, y, s], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{3n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.mul{7n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{2n}}}}}, {==}, (j, (A.max.r(h2, m2), {==}))))
    case By.Know.nil{} True{}:
      +w0 = Nat.double(By.Know.bytes(By.Know.nil{}, True{}))
      Li.lin([h, h2, s, m, m2, t, w0], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{7n, Li.Ex.v{5n}}}}], Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}}}, Li.Ex.mul{7n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}}}, {==}, (i, (j, {==})))
    case By.Know.imm{} True{}:
      +w0 = Nat.double(By.Know.bytes(By.Know.imm{}, True{}))
      Li.lin([h, h2, s, m, m2, t, w0], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{7n, Li.Ex.v{5n}}}}], Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}}}, Li.Ex.mul{7n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}}}, {==}, (i, (j, {==})))

def more.late(x: By.Know, big: Bool, +h: Nat, +h2: Nat, +m: Nat, +m2: Nat, +s: Nat, +t: Nat, i: Le(h, Nat.add(h2, Nat.mul(L(big), s))), j: Le(m, Nat.add(m2, Nat.mul(L(big), t)))) ->
  Le(By.More.bytes(x, big, True{}, h, m), Nat.add(By.More.bytes(x, big, False{}, h2, m2), Nat.mul(L(big), 1n+Nat.add(s, t)))):
  match x big:
    case By.Know.at{+w} False{}:
      +w0 = By.Know.bytes(By.Know.at{w}, False{})
      Li.lin([h, h2, s, m, m2, t, w0], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{4n, Li.Ex.v{5n}}}}], Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}}}, {==}, (i, (j, {==})))
    case By.Know.list{+a, +b} False{}:
      Li.lin([h, h2, s, t], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, {==}, (i, {==}))
    case By.Know.lab{} False{}:
      +w0 = By.Know.bytes(By.Know.lab{}, False{})
      Li.lin([h, h2, s, m, m2, t, w0], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{4n, Li.Ex.v{5n}}}}], Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}}}, {==}, (i, (j, {==})))
    case By.Know.nil{} False{}:
      Li.lin([m, m2, t, s], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}}}, {==}, (j, {==}))
    case By.Know.imm{} False{}:
      +w0 = By.Know.bytes(By.Know.imm{}, False{})
      Li.lin([h, h2, s, m, m2, t, w0], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{4n, Li.Ex.v{5n}}}}], Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}}}, {==}, (i, (j, {==})))
    case By.Know.at{+w} True{}:
      +w0 = By.Know.bytes(By.Know.at{w}, True{})
      Li.lin([h, h2, s, m, m2, t, w0], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{7n, Li.Ex.v{5n}}}}], Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}}}, Li.Ex.mul{7n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}}}, {==}, (i, (j, {==})))
    case By.Know.list{+a, +b} True{}:
      Li.lin([h, h2, s, t], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{2n}}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, {==}, (i, {==}))
    case By.Know.lab{} True{}:
      +w0 = By.Know.bytes(By.Know.lab{}, True{})
      Li.lin([h, h2, s, m, m2, t, w0], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{7n, Li.Ex.v{5n}}}}], Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}}}, Li.Ex.mul{7n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}}}, {==}, (i, (j, {==})))
    case By.Know.nil{} True{}:
      Li.lin([m, m2, t, s], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{2n}}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}}}, {==}, (j, {==}))
    case By.Know.imm{} True{}:
      +w0 = By.Know.bytes(By.Know.imm{}, True{})
      Li.lin([h, h2, s, m, m2, t, w0], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{7n, Li.Ex.v{5n}}}}], Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}}}, Li.Ex.mul{7n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}}}, {==}, (i, (j, {==})))

def mul.le(n: Nat, +a: Nat, +b: Nat, +h: Le(a, b)) -> Le(Nat.mul(n, a), Nat.mul(n, b)):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      A.le.sum(a, b, Nat.mul(p, a), Nat.mul(p, b), h, mul.le(p, a, b, h))

# a function or a thunk: only one that captures nothing leaves the cells pending
def hold.late(n: Nat, +big: Bool, +c: Cd.Code, +e: List<&2, By.Know>, +k: Nat, +s: Nat,
  ih: Le(By.Code.bytes(c, big, By.Env.with(e, [By.Know.imm{}]), k, True{}), Nat.add(By.Code.bytes(c, big, By.Env.with(e, [By.Know.imm{}]), k, False{}), Nat.mul(L(big), s)))) ->
  Le(By.Code.bytes(c, big, By.Env.with(e, [By.Hold.know(n, big)]), k, By.Hold.late(n, True{})), Nat.add(By.Code.bytes(c, big, By.Env.with(e, [By.Hold.know(n, big)]), k, By.Hold.late(n, False{})), Nat.mul(L(big), Nat.max(1n, s)))):
  match n:
    case 0n:
      +x = By.Code.bytes(c, big, By.Env.with(e, [By.Know.imm{}]), k, True{})
      +y = By.Code.bytes(c, big, By.Env.with(e, [By.Know.imm{}]), k, False{})
      K.le.trans(x, Nat.add(y, Nat.mul(L(big), s)), Nat.add(y, Nat.mul(L(big), Nat.max(1n, s))), ih, K.le.mono(y, Nat.mul(L(big), s), Nat.mul(L(big), Nat.max(1n, s)), mul.le(L(big), s, Nat.max(1n, s), A.max.r(1n, s))))
    case 1n+_:
      K.le.add(By.Code.bytes(c, big, By.Env.with(e, [By.Know.loc(big)]), k, True{}), Nat.mul(L(big), Nat.max(1n, s)))

# what the pending cells add to the bytes of c
def saves.le(c: Cd.Code, big: Bool, +e: List<&2, By.Know>, +k: Nat) -> Le(By.Code.bytes(c, big, e, k, True{}), Nat.add(By.Code.bytes(c, big, e, k, False{}), Nat.mul(L(big), By.Code.saves(c)))):
  match c big:
    case Cd.Code.stuck{} False{}:
      Li.lin([], Nil{}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.k{4n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.k{0n}}, Li.Ex.mul{4n, Li.Ex.k{1n}}}, {==}, {==})
    case Cd.Code.ret{+a} False{}:
      Li.lin([Nat.double(k), By.Atom.bytes(a, e, False{})], Nil{}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.mul{4n, Li.Ex.k{1n}}}, {==}, {==})
    case Cd.Code.lit{+v} False{}:
      K.le.add(By.Code.bytes(Cd.Code.lit{v}, False{}, e, k, True{}), Nat.mul(4n, 0n))
    case Cd.Code.eval{+a} False{}:
      Li.lin([Nat.mul(4n, k), Nat.mul(8n, By.Atom.bytes(a, e, False{}))], Nil{}, Li.Ex.add{Li.Ex.k{62n}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{62n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.mul{4n, Li.Ex.k{3n}}}, {==}, {==})
    case Cd.Code.app{+d, +f, +x} False{}:
      Li.lin([By.Two(d, 39n, 46n), k, Nat.mul(5n, By.Atom.bytes(f, e, False{})), By.Atom.bytes(x, e, False{})], Nil{}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, Li.Ex.mul{4n, Li.Ex.k{2n}}}, {==}, {==})
    case Cd.Code.apply{+t, +f, +p} False{}:
      Li.lin([k, By.Atom.bytes(f, e, False{}), By.Atom.bytes(p, e, False{})], Nil{}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}, Li.Ex.mul{4n, Li.Ex.k{1n}}}, {==}, {==})
    case Cd.Code.call{+key, +as} False{}:
      Li.lin([k, By.Args.bytes(as, e, False{})], Nil{}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.mul{4n, Li.Ex.k{1n}}}, {==}, {==})
    case Cd.Code.jump{+key} False{}:
      Li.lin([k], Nil{}, Li.Ex.add{Li.Ex.k{9n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{9n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{0n}}}, Li.Ex.mul{4n, Li.Ex.k{1n}}}, {==}, {==})
    case Cd.Code.min{+a, +b} False{}:
      Li.lin([Nat.double(k), By.Atom.bytes(a, e, False{}), By.Atom.bytes(b, e, False{})], Nil{}, Li.Ex.add{Li.Ex.k{41n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{41n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}, Li.Ex.mul{4n, Li.Ex.k{1n}}}, {==}, {==})
    case Cd.Code.push{+f, +as, +c} False{}:
      K.le.add(By.Code.bytes(Cd.Code.push{f, as, c}, False{}, e, k, True{}), Nat.mul(4n, 0n))
    case Cd.Code.pap{+key, +d, +a, +c} False{}:
      K.le.add(By.Code.bytes(Cd.Code.pap{key, d, a, c}, False{}, e, k, True{}), Nat.mul(4n, 0n))
    case Cd.Code.tup{+q, +a, +b, +c} False{}:
      K.le.add(By.Code.bytes(Cd.Code.tup{q, a, b, c}, False{}, e, k, True{}), Nat.mul(4n, 0n))
    case Cd.Code.clo{+d, +f, +as, +c} False{}:
      +xs = By.Atoms.know(as, e)
      +n = By.Caps.count(xs)
      +fe = By.Caps.know(xs, [By.Know.at{2n}])
      +b = By.Block.bytes(f, fe, By.Fun.words(d), 2n, By.Code.bytes(f, False{}, fe, 2n, False{}), By.Code.bytes(f, True{}, fe, 2n, False{}))
      +z = By.Hold.bytes(n, False{}, xs)
      +w = By.Hold.know(n, False{})
      +r = By.Code.bytes(c, False{}, By.Env.with(e, [w]), k, By.Hold.late(n, True{}))
      +r2 = By.Code.bytes(c, False{}, By.Env.with(e, [w]), k, By.Hold.late(n, False{}))
      +s = Nat.max(1n, By.Code.saves(c))
      Li.lin([r, r2, s, z, b], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}], Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}, Li.Ex.mul{4n, Li.Ex.v{2n}}}, {==}, (hold.late(n, False{}, c, e, k, By.Code.saves(c), saves.le(c, False{}, By.Env.with(e, [By.Know.imm{}]), k)), {==}))
    case Cd.Code.exp{+f, +as, +c} False{}:
      +xs = By.Atoms.know(as, e)
      +n = By.Caps.count(xs)
      +fe = By.Caps.know(xs, Nil{})
      +b = By.Block.bytes(f, fe, 2n, 2n, By.Code.bytes(f, False{}, fe, 2n, False{}), By.Code.bytes(f, True{}, fe, 2n, False{}))
      +z = By.Hold.bytes(n, False{}, xs)
      +w = By.Hold.know(n, False{})
      +r = By.Code.bytes(c, False{}, By.Env.with(e, [w]), k, By.Hold.late(n, True{}))
      +r2 = By.Code.bytes(c, False{}, By.Env.with(e, [w]), k, By.Hold.late(n, False{}))
      +s = Nat.max(1n, By.Code.saves(c))
      Li.lin([r, r2, s, z, b], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}], Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}, Li.Ex.mul{4n, Li.Ex.v{2n}}}, {==}, (hold.late(n, False{}, c, e, k, By.Code.saves(c), saves.le(c, False{}, By.Env.with(e, [By.Know.imm{}]), k)), {==}))
    case Cd.Code.con{+a, +b, +c} False{}:
      Li.lin([By.Atom.bytes(a, e, False{}), By.Atom.bytes(b, e, False{}), By.Code.bytes(c, False{}, By.Env.with(e, [By.Know.list{By.Atom.know(a, e), By.Atom.know(b, e)}]), k, False{})], Nil{}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}}, Li.Ex.mul{4n, Li.Ex.k{1n}}}, {==}, {==})
    case Cd.Code.open{+a, +c} False{}:
      open.late(By.Atom.know(a, e), False{}, c, e, k, By.Code.saves(c), +x => +y => saves.le(c, False{}, By.Env.with(e, [x, y]), k))
    case Cd.Code.split{+d, +a, +c} False{}:
      Li.lin([Nat.mul(3n, By.Atom.bytes(a, e, False{})), By.Code.bytes(c, False{}, By.Env.with(e, [By.Know.load(False{}), By.Know.load(False{})]), k, False{})], Nil{}, Li.Ex.add{Li.Ex.k{59n}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{59n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.mul{4n, Li.Ex.k{4n}}}, {==}, {==})
    case Cd.Code.unpair{+a, +c} False{}:
      Li.lin([Nat.mul(3n, By.Atom.bytes(a, e, False{})), By.Code.bytes(c, False{}, By.Env.with(e, [By.Know.loc(False{}), By.Know.load(False{}), By.Know.load(False{})]), k, False{})], Nil{}, Li.Ex.add{Li.Ex.k{66n}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{66n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.mul{4n, Li.Ex.k{4n}}}, {==}, {==})
    case Cd.Code.data{+a, +c} False{}:
      Li.lin([By.Code.bytes(c, False{}, e, k, True{}), By.Code.bytes(c, False{}, e, k, False{}), By.Code.saves(c), By.Atom.bytes(a, e, False{})], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}], Li.Ex.add{Li.Ex.k{17n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{17n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}, {==}, (saves.le(c, False{}, e, k), {==}))
    case Cd.Code.rfl{+a, +c} False{}:
      Li.lin([By.Code.bytes(c, False{}, e, k, True{}), By.Code.bytes(c, False{}, e, k, False{}), By.Code.saves(c), By.Atom.bytes(a, e, False{})], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}], Li.Ex.add{Li.Ex.k{18n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{18n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}, {==}, (saves.le(c, False{}, e, k), {==}))
    case Cd.Code.mat{+a, +key, +h, +m} False{}:
      mat.late(By.Atom.know(a, e), False{}, By.Code.bytes(h, False{}, e, k, True{}), By.Code.bytes(h, False{}, e, k, False{}), By.Code.bytes(m, False{}, e, k, True{}), By.Code.bytes(m, False{}, e, k, False{}), By.Code.saves(h), By.Code.saves(m), saves.le(h, False{}, e, k), saves.le(m, False{}, e, k))
    case Cd.Code.more{+a, +h, +m} False{}:
      more.late(By.Atom.know(a, e), False{}, By.Code.bytes(h, False{}, e, k, True{}), By.Code.bytes(h, False{}, e, k, False{}), By.Code.bytes(m, False{}, e, k, True{}), By.Code.bytes(m, False{}, e, k, False{}), By.Code.saves(h), By.Code.saves(m), saves.le(h, False{}, e, k), saves.le(m, False{}, e, k))
    case Cd.Code.case{+a, +key, +n, +h, +m} False{}:
      Li.lin([Nat.mul(3n, By.Atom.bytes(a, e, False{})), Nat.mul(60n, n), By.Code.bytes(h, False{}, By.Env.with(e, Con{By.Know.loc(False{}), By.Loads.know(n, False{})}), k, False{}), By.Code.bytes(m, False{}, By.Env.with(e, [By.Know.loc(False{})]), k, False{})], Nil{}, Li.Ex.add{Li.Ex.k{140n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{140n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.mul{4n, Li.Ex.k{4n}}}, {==}, {==})
    case Cd.Code.cut{+as, +c} False{}:
      saves.le(c, False{}, By.Atoms.know(as, e), k)
    case Cd.Code.stuck{} True{}:
      Li.lin([], Nil{}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{10n}, Li.Ex.k{0n}}, Li.Ex.mul{7n, Li.Ex.k{1n}}}, {==}, {==})
    case Cd.Code.ret{+a} True{}:
      Li.lin([Nat.double(k), By.Atom.bytes(a, e, True{})], Nil{}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.mul{7n, Li.Ex.k{1n}}}, {==}, {==})
    case Cd.Code.lit{+v} True{}:
      K.le.add(By.Code.bytes(Cd.Code.lit{v}, True{}, e, k, True{}), Nat.mul(7n, 0n))
    case Cd.Code.eval{+a} True{}:
      Li.lin([Nat.mul(4n, k), Nat.mul(8n, By.Atom.bytes(a, e, True{}))], Nil{}, Li.Ex.add{Li.Ex.k{74n}, Li.Ex.add{Li.Ex.k{21n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{74n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.mul{7n, Li.Ex.k{3n}}}, {==}, {==})
    case Cd.Code.app{+d, +f, +x} True{}:
      Li.lin([By.Two(d, 47n, 54n), k, Nat.mul(5n, By.Atom.bytes(f, e, True{})), By.Atom.bytes(x, e, True{})], Nil{}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, Li.Ex.mul{7n, Li.Ex.k{2n}}}, {==}, {==})
    case Cd.Code.apply{+t, +f, +p} True{}:
      Li.lin([k, By.Atom.bytes(f, e, True{}), By.Atom.bytes(p, e, True{})], Nil{}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}, Li.Ex.mul{7n, Li.Ex.k{1n}}}, {==}, {==})
    case Cd.Code.call{+key, +as} True{}:
      Li.lin([k, By.Args.bytes(as, e, True{})], Nil{}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.mul{7n, Li.Ex.k{1n}}}, {==}, {==})
    case Cd.Code.jump{+key} True{}:
      Li.lin([k], Nil{}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{0n}}}, Li.Ex.mul{7n, Li.Ex.k{1n}}}, {==}, {==})
    case Cd.Code.min{+a, +b} True{}:
      Li.lin([Nat.double(k), By.Atom.bytes(a, e, True{}), By.Atom.bytes(b, e, True{})], Nil{}, Li.Ex.add{Li.Ex.k{71n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{71n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}, Li.Ex.mul{7n, Li.Ex.k{1n}}}, {==}, {==})
    case Cd.Code.push{+f, +as, +c} True{}:
      K.le.add(By.Code.bytes(Cd.Code.push{f, as, c}, True{}, e, k, True{}), Nat.mul(7n, 0n))
    case Cd.Code.pap{+key, +d, +a, +c} True{}:
      K.le.add(By.Code.bytes(Cd.Code.pap{key, d, a, c}, True{}, e, k, True{}), Nat.mul(7n, 0n))
    case Cd.Code.tup{+q, +a, +b, +c} True{}:
      K.le.add(By.Code.bytes(Cd.Code.tup{q, a, b, c}, True{}, e, k, True{}), Nat.mul(7n, 0n))
    case Cd.Code.clo{+d, +f, +as, +c} True{}:
      +xs = By.Atoms.know(as, e)
      +n = By.Caps.count(xs)
      +fe = By.Caps.know(xs, [By.Know.at{2n}])
      +b = By.Block.bytes(f, fe, By.Fun.words(d), 2n, By.Code.bytes(f, False{}, fe, 2n, False{}), By.Code.bytes(f, True{}, fe, 2n, False{}))
      +z = By.Hold.bytes(n, True{}, xs)
      +w = By.Hold.know(n, True{})
      +r = By.Code.bytes(c, True{}, By.Env.with(e, [w]), k, By.Hold.late(n, True{}))
      +r2 = By.Code.bytes(c, True{}, By.Env.with(e, [w]), k, By.Hold.late(n, False{}))
      +s = Nat.max(1n, By.Code.saves(c))
      Li.lin([r, r2, s, z, b], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{2n}}}}], Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}, Li.Ex.mul{7n, Li.Ex.v{2n}}}, {==}, (hold.late(n, True{}, c, e, k, By.Code.saves(c), saves.le(c, True{}, By.Env.with(e, [By.Know.imm{}]), k)), {==}))
    case Cd.Code.exp{+f, +as, +c} True{}:
      +xs = By.Atoms.know(as, e)
      +n = By.Caps.count(xs)
      +fe = By.Caps.know(xs, Nil{})
      +b = By.Block.bytes(f, fe, 2n, 2n, By.Code.bytes(f, False{}, fe, 2n, False{}), By.Code.bytes(f, True{}, fe, 2n, False{}))
      +z = By.Hold.bytes(n, True{}, xs)
      +w = By.Hold.know(n, True{})
      +r = By.Code.bytes(c, True{}, By.Env.with(e, [w]), k, By.Hold.late(n, True{}))
      +r2 = By.Code.bytes(c, True{}, By.Env.with(e, [w]), k, By.Hold.late(n, False{}))
      +s = Nat.max(1n, By.Code.saves(c))
      Li.lin([r, r2, s, z, b], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{2n}}}}], Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}, Li.Ex.mul{7n, Li.Ex.v{2n}}}, {==}, (hold.late(n, True{}, c, e, k, By.Code.saves(c), saves.le(c, True{}, By.Env.with(e, [By.Know.imm{}]), k)), {==}))
    case Cd.Code.con{+a, +b, +c} True{}:
      Li.lin([By.Atom.bytes(a, e, True{}), By.Atom.bytes(b, e, True{}), By.Code.bytes(c, True{}, By.Env.with(e, [By.Know.list{By.Atom.know(a, e), By.Atom.know(b, e)}]), k, False{})], Nil{}, Li.Ex.add{Li.Ex.k{26n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{26n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}}, Li.Ex.mul{7n, Li.Ex.k{1n}}}, {==}, {==})
    case Cd.Code.open{+a, +c} True{}:
      open.late(By.Atom.know(a, e), True{}, c, e, k, By.Code.saves(c), +x => +y => saves.le(c, True{}, By.Env.with(e, [x, y]), k))
    case Cd.Code.split{+d, +a, +c} True{}:
      Li.lin([Nat.mul(3n, By.Atom.bytes(a, e, True{})), By.Code.bytes(c, True{}, By.Env.with(e, [By.Know.load(True{}), By.Know.load(True{})]), k, False{})], Nil{}, Li.Ex.add{Li.Ex.k{89n}, Li.Ex.add{Li.Ex.k{26n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{89n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.mul{7n, Li.Ex.k{4n}}}, {==}, {==})
    case Cd.Code.unpair{+a, +c} True{}:
      Li.lin([Nat.mul(3n, By.Atom.bytes(a, e, True{})), By.Code.bytes(c, True{}, By.Env.with(e, [By.Know.loc(True{}), By.Know.load(True{}), By.Know.load(True{})]), k, False{})], Nil{}, Li.Ex.add{Li.Ex.k{98n}, Li.Ex.add{Li.Ex.k{26n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{98n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.mul{7n, Li.Ex.k{4n}}}, {==}, {==})
    case Cd.Code.data{+a, +c} True{}:
      Li.lin([By.Code.bytes(c, True{}, e, k, True{}), By.Code.bytes(c, True{}, e, k, False{}), By.Code.saves(c), By.Atom.bytes(a, e, True{})], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{2n}}}}], Li.Ex.add{Li.Ex.k{21n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{21n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}, Li.Ex.mul{7n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}, {==}, (saves.le(c, True{}, e, k), {==}))
    case Cd.Code.rfl{+a, +c} True{}:
      Li.lin([By.Code.bytes(c, True{}, e, k, True{}), By.Code.bytes(c, True{}, e, k, False{}), By.Code.saves(c), By.Atom.bytes(a, e, True{})], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{2n}}}}], Li.Ex.add{Li.Ex.k{22n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{22n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}, Li.Ex.mul{7n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}, {==}, (saves.le(c, True{}, e, k), {==}))
    case Cd.Code.mat{+a, +key, +h, +m} True{}:
      mat.late(By.Atom.know(a, e), True{}, By.Code.bytes(h, True{}, e, k, True{}), By.Code.bytes(h, True{}, e, k, False{}), By.Code.bytes(m, True{}, e, k, True{}), By.Code.bytes(m, True{}, e, k, False{}), By.Code.saves(h), By.Code.saves(m), saves.le(h, True{}, e, k), saves.le(m, True{}, e, k))
    case Cd.Code.more{+a, +h, +m} True{}:
      more.late(By.Atom.know(a, e), True{}, By.Code.bytes(h, True{}, e, k, True{}), By.Code.bytes(h, True{}, e, k, False{}), By.Code.bytes(m, True{}, e, k, True{}), By.Code.bytes(m, True{}, e, k, False{}), By.Code.saves(h), By.Code.saves(m), saves.le(h, True{}, e, k), saves.le(m, True{}, e, k))
    case Cd.Code.case{+a, +key, +n, +h, +m} True{}:
      Li.lin([Nat.mul(3n, By.Atom.bytes(a, e, True{})), Nat.mul(84n, n), By.Code.bytes(h, True{}, By.Env.with(e, Con{By.Know.loc(True{}), By.Loads.know(n, True{})}), k, False{}), By.Code.bytes(m, True{}, By.Env.with(e, [By.Know.loc(True{})]), k, False{})], Nil{}, Li.Ex.add{Li.Ex.k{190n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{26n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{190n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.mul{7n, Li.Ex.k{4n}}}, {==}, {==})
    case Cd.Code.cut{+as, +c} True{}:
      saves.le(c, True{}, By.Atoms.know(as, e), k)

# Blocks
# ------

def sub.le(+n: Nat, a: Nat, b: Nat, h: Le(a, b)) -> Le(Nat.sub(a, n), Nat.sub(b, n)):
  match n a b:
    case 0n +a0 +b0:
      %Equal.sym(Nat, Nat.sub(a0, 0n), a0, K.sub.zero(a0)) : Le(_, Nat.sub(b0, 0n))
      %Equal.sym(Nat, Nat.sub(b0, 0n), b0, K.sub.zero(b0)) : Le(a0, _)
      h
    case 1n+_ 0n +b0:
      K.le.of_zero(Nat.sub(b0, n))
    case 1n+(+p) 1n+(+a1) 1n+(+b1):
      sub.le(p, a1, b1, h)
    case 1n+(+p) 1n+(+a1) 0n:
      K.ff(Le(Nat.sub(1n+a1, 1n+p), 0n), h)

def fun.le(+nw: Nat, +x: Nat, +x2: Nat, +y: Nat, +y2: Nat, +h: Le(x, x2), +g: Le(y, y2)) -> Le(By.Fun.bytes(nw, x, y), By.Fun.bytes(nw, x2, y2)):
  +d = Nat.double(nw)
  A.max.two(Nat.add(46n, Nat.add(d, x)), Nat.sub(Nat.add(68n, Nat.add(d, y)), 240n), Nat.add(46n, Nat.add(d, x2)), Nat.sub(Nat.add(68n, Nat.add(d, y2)), 240n),
    Li.lin([x, x2, d], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.k{46n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{46n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}}, {==}, (h, {==})),
    sub.le(240n, Nat.add(68n, Nat.add(d, y)), Nat.add(68n, Nat.add(d, y2)), Li.lin([y, y2, d], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.k{68n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{68n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}}, {==}, (g, {==}))))

def atom.le(+a: Cd.Atom, +e: List<&2, By.Know>, +f: List<&2, By.Know>, +big: Bool, h: All(e, f, big)) -> Le(By.Atom.bytes(a, e, big), By.Atom.bytes(a, f, big)):
  bytes.le(By.Atom.know(a, e), By.Atom.know(a, f), big, know.le(a, e, f, big, h))

def mul.mono(n: Nat, +a: Nat, +b: Nat, +h: Le(a, b)) -> Le(Nat.mul(n, a), Nat.mul(n, b)):
  mul.le(n, a, b, h)

def double.le(a: Nat, b: Nat, h: Le(a, b)) -> Le(Nat.double(a), Nat.double(b)):
  match a b:
    case 0n +b0:
      K.le.of_zero(Nat.double(b0))
    case 1n+(+p) 1n+(+q):
      double.le(p, q, h)
    case 1n+(+p) 0n:
      K.ff(Le(Nat.double(1n+p), 0n), h)

def block.le(c: Cd.Code, +e: List<&2, By.Know>, +f: List<&2, By.Know>, +nw: Nat, +k: Nat, +j: Nat, +x: Nat, +x2: Nat, +y: Nat, +y2: Nat, +h: All(e, f, False{}), +hk: Le(k, j), hx: Le(x, x2), hy: Le(y, y2)) ->
  Le(By.Block.bytes(c, e, nw, k, x, y), By.Block.bytes(c, f, nw, j, x2, y2)):
  match c:
    case Cd.Code.apply{_, +g, +p}:
      Li.lin([k, j, By.Atom.bytes(g, e, False{}), By.Atom.bytes(g, f, False{}), By.Atom.bytes(p, e, False{}), By.Atom.bytes(p, f, False{})], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{5n}}}}, {==}, (hk, (atom.le(g, e, f, False{}, h), (atom.le(p, e, f, False{}, h), {==}))))
    case Cd.Code.min{+g, +p}:
      Li.lin([Nat.double(k), Nat.double(j), By.Atom.bytes(g, e, False{}), By.Atom.bytes(g, f, False{}), By.Atom.bytes(p, e, False{}), By.Atom.bytes(p, f, False{})], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.k{36n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}}, Li.Ex.add{Li.Ex.k{36n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{5n}}}}, {==}, (double.le(k, j, hk), (atom.le(g, e, f, False{}, h), (atom.le(p, e, f, False{}, h), {==}))))
    case Cd.Code.app{+d, +g, +p}:
      +t = By.Two(d, 42n, 49n)
      +u = Nat.mul(5n, By.Atom.bytes(g, e, False{}))
      +v = Nat.mul(5n, By.Atom.bytes(g, f, False{}))
      Li.lin([k, j, u, v, By.Atom.bytes(p, e, False{}), By.Atom.bytes(p, f, False{}), t], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{5n}}}}, {==}, (hk, (mul.le(5n, By.Atom.bytes(g, e, False{}), By.Atom.bytes(g, f, False{}), atom.le(g, e, f, False{}, h)), (atom.le(p, e, f, False{}, h), {==}))))
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.cut{_, Cd.Code.stuck{}}}}:
      {==}
    case Cd.Code.ret{_}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.lit{_}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.eval{_}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.call{_, _}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.jump{_}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.push{_, _, _}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.tup{_, _, _, _}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.clo{_, _, _, _}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.exp{_, _, _}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.pap{_, _, _, _}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.open{_, _}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.split{_, _, _}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.unpair{_, _}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.data{_, _}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.mat{_, _, _, _}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.case{_, _, _, _, _}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.rfl{_, _}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.cut{_, _}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.more{_, _, _}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.stuck{}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.ret{_}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.lit{_}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.eval{_}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.app{_, _, _}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.apply{_, _, _}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.call{_, _}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.jump{_}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.push{_, _, _}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.tup{_, _, _, _}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.clo{_, _, _, _}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.exp{_, _, _}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.pap{_, _, _, _}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.open{_, _}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.split{_, _, _}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.unpair{_, _}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.data{_, _}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.mat{_, _, _, _}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.case{_, _, _, _, _}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.rfl{_, _}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.min{_, _}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.cut{_, _}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.more{_, _, _}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.stuck{}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.ret{_}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.lit{_}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.eval{_}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.app{_, _, _}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.apply{_, _, _}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.call{_, _}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.jump{_}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.push{_, _, _}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.tup{_, _, _, _}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, _}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.clo{_, _, _, _}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.exp{_, _, _}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.pap{_, _, _, _}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.open{_, _}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.split{_, _, _}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.unpair{_, _}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.data{_, _}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.mat{_, _, _, _}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.case{_, _, _, _, _}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.rfl{_, _}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.min{_, _}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.more{_, _, _}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.stuck{}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.cut{_, Cd.Code.ret{_}}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.cut{_, Cd.Code.lit{_}}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.cut{_, Cd.Code.eval{_}}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.cut{_, Cd.Code.app{_, _, _}}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.cut{_, Cd.Code.apply{_, _, _}}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.cut{_, Cd.Code.call{_, _}}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.cut{_, Cd.Code.jump{_}}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.cut{_, Cd.Code.push{_, _, _}}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.cut{_, Cd.Code.tup{_, _, _, _}}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.cut{_, Cd.Code.con{_, _, _}}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.cut{_, Cd.Code.clo{_, _, _, _}}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.cut{_, Cd.Code.exp{_, _, _}}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.cut{_, Cd.Code.pap{_, _, _, _}}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.cut{_, Cd.Code.open{_, _}}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.cut{_, Cd.Code.split{_, _, _}}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.cut{_, Cd.Code.unpair{_, _}}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.cut{_, Cd.Code.data{_, _}}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.cut{_, Cd.Code.mat{_, _, _, _}}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.cut{_, Cd.Code.case{_, _, _, _, _}}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.cut{_, Cd.Code.rfl{_, _}}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.cut{_, Cd.Code.min{_, _}}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.cut{_, Cd.Code.cut{_, _}}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.cut{_, Cd.Code.more{_, _, _}}}}:
      fun.le(nw, x, x2, y, y2, hx, hy)

# Codes
# -----

def Few(l: Bool, n: Nat) -> Data:
  match l:
    case False{}:
      Ok(True{})
    case True{}:
      Ok(Nat.is_lt(n, 4n))

# fewer: a part of the code
def few.max(l: Bool, s: Nat, h: Few(l, Nat.max(1n, s))) -> Few(l, s):
  match l s:
    case False{} _:
      {==}
    case True{} 0n:
      {==}
    case True{} 1n+_:
      h

def few.more(l: Bool, -s: Nat, -n: Nat, h: Few(l, n), g: Ok(Nat.is_lt(n, 4n)) -> Ok(Nat.is_lt(s, 4n))) -> Few(l, s):
  match l:
    case False{}:
      {==}
    case True{}:
      g(h)

def lt.le(a: Nat, b: Nat, h: Ok(Nat.is_lt(a, b))) -> Le(1n+a, b):
  match a b:
    case 0n 1n+(+q):
      K.le.of_zero(q)
    case 1n+(+p) 1n+(+q):
      lt.le(p, q, h)
    case 0n 0n:
      K.ff(Le(1n, 0n), h)
    case 1n+(+p) 0n:
      K.ff(Le(2n+p, 0n), h)

def le.lt(a: Nat, b: Nat, h: Le(1n+a, b)) -> Ok(Nat.is_lt(a, b)):
  match a b:
    case 0n 1n+_:
      {==}
    case 1n+(+p) 1n+(+q):
      le.lt(p, q, h)
    case 0n 0n:
      K.ff(Ok(Nat.is_lt(0n, 0n)), h)
    case 1n+(+p) 0n:
      K.ff(Ok(Nat.is_lt(1n+p, 0n)), h)

def lt.part(+a: Nat, +b: Nat, +c: Nat, h: Le(a, b), g: Ok(Nat.is_lt(b, c))) -> Ok(Nat.is_lt(a, c)):
  le.lt(a, c, K.le.trans(1n+a, 1n+b, c, h, lt.le(b, c, g)))

# a list taken apart. A known one is free; when cells are pending, the rest may pay for them
# up to three times, which the calls for an unknown list outweigh
def open.at(big: Bool, +x: Nat, +x2: Nat, +y: Nat, +s: Nat, +w: Nat, +t: Nat, i: Le(x, Nat.add(x2, Nat.mul(L(big), s))), hs: Le(1n+s, 4n), g: Le(x2, y)) -> Le(x, Nat.add(By.Two(big, 24n, 52n), Nat.add(t, Nat.add(w, y)))):
  match big:
    case False{}:
      Li.lin([x, x2, s, y, t, w], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}, Li.Hy{4n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.k{4n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{3n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{3n}}}}, {==}, (i, (hs, (g, {==}))))
    case True{}:
      Li.lin([x, x2, s, y, t, w], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{2n}}}}, Li.Hy{7n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.k{4n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{3n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{52n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{3n}}}}, {==}, (i, (hs, (g, {==}))))

def open.list(l: Bool, +big: Bool, +c: Cd.Code, +e: List<&2, By.Know>, +k: Nat, +y: Nat, +w: Nat, +t: Nat, hs: Few(l, By.Code.saves(c)), g: Le(By.Code.bytes(c, big, e, k, False{}), y)) ->
  Le(By.Code.bytes(c, big, e, k, l), Nat.add(By.Two(big, 24n, 52n), Nat.add(t, Nat.add(w, y)))):
  match l:
    case False{}:
      +x = By.Code.bytes(c, big, e, k, False{})
      Li.lin([x, y, By.Two(big, 24n, 52n), t, w], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}}, {==}, (g, {==}))
    case True{}:
      open.at(big, By.Code.bytes(c, big, e, k, True{}), By.Code.bytes(c, big, e, k, False{}), y, By.Code.saves(c), w, t, saves.le(c, big, e, k), lt.le(By.Code.saves(c), 4n, hs), g)

def open.le(x: By.Know, y: By.Know, +big: Bool, +c: Cd.Code, +e: List<&2, By.Know>, +f: List<&2, By.Know>, +k: Nat, +j: Nat, +l: Bool, +m: Bool, h: Below(x, y, big), +he: All(e, f, big), hl: implies(l, m), +hs: Few(l, By.Code.saves(c)),
  ih: @+a: By.Know -> @+b: By.Know -> @+d: By.Know -> @+g: By.Know -> @+u: Bool -> @+v: Bool -> Below(a, d, big) -> Below(b, g, big) -> implies(u, v) -> Few(u, By.Code.saves(c)) -> Le(By.Code.bytes(c, big, By.Env.with(e, [a, b]), k, u), By.Code.bytes(c, big, By.Env.with(f, [d, g]), j, v))) ->
  Le(By.Open.bytes(x, big, l, x => y => l => By.Code.bytes(c, big, By.Env.with(e, [x, y]), k, l)), By.Open.bytes(y, big, m, x => y => l => By.Code.bytes(c, big, By.Env.with(f, [x, y]), j, l))):
  match x y:
    case By.Know.at{+v} By.Know.at{+w}:
      +o = By.Two(big, 24n, 52n)
      +p = Nat.double(By.Know.bytes(By.Know.at{v}, big))
      +q = Nat.double(By.Know.bytes(By.Know.at{w}, big))
      +r = By.Code.bytes(c, big, By.Env.with(e, [By.Know.head(big), By.Know.tail()]), k, False{})
      +s = By.Code.bytes(c, big, By.Env.with(f, [By.Know.head(big), By.Know.tail()]), j, False{})
      Li.lin([By.Late(l, big), By.Late(m, big), p, q, r, s, o], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{5n}}}}, {==}, (late.le(l, m, big, hl), (double.le(By.Know.bytes(By.Know.at{v}, big), By.Know.bytes(By.Know.at{w}, big), bytes.le(By.Know.at{v}, By.Know.at{w}, big, h)), (ih(By.Know.head(big), By.Know.tail(), By.Know.head(big), By.Know.tail(), False{}, False{}, refl(By.Know.head(big), big), refl(By.Know.tail(), big), {==}, {==}), {==}))))
    case By.Know.at{+v} By.Know.list{+d, +g}:
      K.ff(Le(By.Open.bytes(By.Know.at{v}, big, l, x => y => l => By.Code.bytes(c, big, By.Env.with(e, [x, y]), k, l)), By.Open.bytes(By.Know.list{d, g}, big, m, x => y => l => By.Code.bytes(c, big, By.Env.with(f, [x, y]), j, l))), h)
    case By.Know.at{+v} By.Know.lab{}:
      K.ff(Le(By.Open.bytes(By.Know.at{v}, big, l, x => y => l => By.Code.bytes(c, big, By.Env.with(e, [x, y]), k, l)), By.Open.bytes(By.Know.lab{}, big, m, x => y => l => By.Code.bytes(c, big, By.Env.with(f, [x, y]), j, l))), h)
    case By.Know.at{+v} By.Know.nil{}:
      K.ff(Le(By.Open.bytes(By.Know.at{v}, big, l, x => y => l => By.Code.bytes(c, big, By.Env.with(e, [x, y]), k, l)), By.Open.bytes(By.Know.nil{}, big, m, x => y => l => By.Code.bytes(c, big, By.Env.with(f, [x, y]), j, l))), h)
    case By.Know.at{+v} By.Know.imm{}:
      K.ff(Le(By.Open.bytes(By.Know.at{v}, big, l, x => y => l => By.Code.bytes(c, big, By.Env.with(e, [x, y]), k, l)), By.Open.bytes(By.Know.imm{}, big, m, x => y => l => By.Code.bytes(c, big, By.Env.with(f, [x, y]), j, l))), h)
    case By.Know.list{+a, +b} By.Know.at{+w}:
      (_, h2) = h
      (h3, h4) = h2
      open.list(l, big, c, By.Env.with(e, [a, b]), k, By.Code.bytes(c, big, By.Env.with(f, [By.Know.head(big), By.Know.tail()]), j, False{}), Nat.double(w), By.Late(m, big), hs, ih(a, b, By.Know.head(big), By.Know.tail(), False{}, False{}, h3, h4, {==}, {==}))
    case By.Know.list{+a, +b} By.Know.list{+d, +g}:
      (h1, h2) = h
      ih(a, b, d, g, l, m, h1, h2, hl, hs)
    case By.Know.list{+a, +b} By.Know.lab{}:
      K.ff(Le(By.Open.bytes(By.Know.list{a, b}, big, l, x => y => l => By.Code.bytes(c, big, By.Env.with(e, [x, y]), k, l)), By.Open.bytes(By.Know.lab{}, big, m, x => y => l => By.Code.bytes(c, big, By.Env.with(f, [x, y]), j, l))), h)
    case By.Know.list{+a, +b} By.Know.nil{}:
      K.ff(Le(By.Open.bytes(By.Know.list{a, b}, big, l, x => y => l => By.Code.bytes(c, big, By.Env.with(e, [x, y]), k, l)), By.Open.bytes(By.Know.nil{}, big, m, x => y => l => By.Code.bytes(c, big, By.Env.with(f, [x, y]), j, l))), h)
    case By.Know.list{+a, +b} By.Know.imm{}:
      K.ff(Le(By.Open.bytes(By.Know.list{a, b}, big, l, x => y => l => By.Code.bytes(c, big, By.Env.with(e, [x, y]), k, l)), By.Open.bytes(By.Know.imm{}, big, m, x => y => l => By.Code.bytes(c, big, By.Env.with(f, [x, y]), j, l))), h)
    case By.Know.lab{} By.Know.at{+w}:
      +o = By.Two(big, 24n, 52n)
      +p = Nat.double(By.Know.bytes(By.Know.lab{}, big))
      +q = Nat.double(By.Know.bytes(By.Know.at{w}, big))
      +r = By.Code.bytes(c, big, By.Env.with(e, [By.Know.head(big), By.Know.tail()]), k, False{})
      +s = By.Code.bytes(c, big, By.Env.with(f, [By.Know.head(big), By.Know.tail()]), j, False{})
      Li.lin([By.Late(l, big), By.Late(m, big), p, q, r, s, o], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{5n}}}}, {==}, (late.le(l, m, big, hl), (double.le(By.Know.bytes(By.Know.lab{}, big), By.Know.bytes(By.Know.at{w}, big), bytes.le(By.Know.lab{}, By.Know.at{w}, big, h)), (ih(By.Know.head(big), By.Know.tail(), By.Know.head(big), By.Know.tail(), False{}, False{}, refl(By.Know.head(big), big), refl(By.Know.tail(), big), {==}, {==}), {==}))))
    case By.Know.lab{} By.Know.list{+d, +g}:
      K.ff(Le(By.Open.bytes(By.Know.lab{}, big, l, x => y => l => By.Code.bytes(c, big, By.Env.with(e, [x, y]), k, l)), By.Open.bytes(By.Know.list{d, g}, big, m, x => y => l => By.Code.bytes(c, big, By.Env.with(f, [x, y]), j, l))), h)
    case By.Know.lab{} By.Know.lab{}:
      +o = By.Two(big, 24n, 52n)
      +p = Nat.double(By.Know.bytes(By.Know.lab{}, big))
      +q = Nat.double(By.Know.bytes(By.Know.lab{}, big))
      +r = By.Code.bytes(c, big, By.Env.with(e, [By.Know.head(big), By.Know.tail()]), k, False{})
      +s = By.Code.bytes(c, big, By.Env.with(f, [By.Know.head(big), By.Know.tail()]), j, False{})
      Li.lin([By.Late(l, big), By.Late(m, big), p, q, r, s, o], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{5n}}}}, {==}, (late.le(l, m, big, hl), (double.le(By.Know.bytes(By.Know.lab{}, big), By.Know.bytes(By.Know.lab{}, big), bytes.le(By.Know.lab{}, By.Know.lab{}, big, {==})), (ih(By.Know.head(big), By.Know.tail(), By.Know.head(big), By.Know.tail(), False{}, False{}, refl(By.Know.head(big), big), refl(By.Know.tail(), big), {==}, {==}), {==}))))
    case By.Know.lab{} By.Know.nil{}:
      K.ff(Le(By.Open.bytes(By.Know.lab{}, big, l, x => y => l => By.Code.bytes(c, big, By.Env.with(e, [x, y]), k, l)), By.Open.bytes(By.Know.nil{}, big, m, x => y => l => By.Code.bytes(c, big, By.Env.with(f, [x, y]), j, l))), h)
    case By.Know.lab{} By.Know.imm{}:
      K.ff(Le(By.Open.bytes(By.Know.lab{}, big, l, x => y => l => By.Code.bytes(c, big, By.Env.with(e, [x, y]), k, l)), By.Open.bytes(By.Know.imm{}, big, m, x => y => l => By.Code.bytes(c, big, By.Env.with(f, [x, y]), j, l))), h)
    case By.Know.nil{} By.Know.at{+w}:
      +o = By.Two(big, 24n, 52n)
      +p = Nat.double(By.Know.bytes(By.Know.nil{}, big))
      +q = Nat.double(By.Know.bytes(By.Know.at{w}, big))
      +r = By.Code.bytes(c, big, By.Env.with(e, [By.Know.head(big), By.Know.tail()]), k, False{})
      +s = By.Code.bytes(c, big, By.Env.with(f, [By.Know.head(big), By.Know.tail()]), j, False{})
      Li.lin([By.Late(l, big), By.Late(m, big), p, q, r, s, o], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{5n}}}}, {==}, (late.le(l, m, big, hl), (double.le(By.Know.bytes(By.Know.nil{}, big), By.Know.bytes(By.Know.at{w}, big), bytes.le(By.Know.nil{}, By.Know.at{w}, big, h)), (ih(By.Know.head(big), By.Know.tail(), By.Know.head(big), By.Know.tail(), False{}, False{}, refl(By.Know.head(big), big), refl(By.Know.tail(), big), {==}, {==}), {==}))))
    case By.Know.nil{} By.Know.list{+d, +g}:
      K.ff(Le(By.Open.bytes(By.Know.nil{}, big, l, x => y => l => By.Code.bytes(c, big, By.Env.with(e, [x, y]), k, l)), By.Open.bytes(By.Know.list{d, g}, big, m, x => y => l => By.Code.bytes(c, big, By.Env.with(f, [x, y]), j, l))), h)
    case By.Know.nil{} By.Know.lab{}:
      K.ff(Le(By.Open.bytes(By.Know.nil{}, big, l, x => y => l => By.Code.bytes(c, big, By.Env.with(e, [x, y]), k, l)), By.Open.bytes(By.Know.lab{}, big, m, x => y => l => By.Code.bytes(c, big, By.Env.with(f, [x, y]), j, l))), h)
    case By.Know.nil{} By.Know.nil{}:
      +o = By.Two(big, 24n, 52n)
      +p = Nat.double(By.Know.bytes(By.Know.nil{}, big))
      +q = Nat.double(By.Know.bytes(By.Know.nil{}, big))
      +r = By.Code.bytes(c, big, By.Env.with(e, [By.Know.head(big), By.Know.tail()]), k, False{})
      +s = By.Code.bytes(c, big, By.Env.with(f, [By.Know.head(big), By.Know.tail()]), j, False{})
      Li.lin([By.Late(l, big), By.Late(m, big), p, q, r, s, o], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{5n}}}}, {==}, (late.le(l, m, big, hl), (double.le(By.Know.bytes(By.Know.nil{}, big), By.Know.bytes(By.Know.nil{}, big), bytes.le(By.Know.nil{}, By.Know.nil{}, big, {==})), (ih(By.Know.head(big), By.Know.tail(), By.Know.head(big), By.Know.tail(), False{}, False{}, refl(By.Know.head(big), big), refl(By.Know.tail(), big), {==}, {==}), {==}))))
    case By.Know.nil{} By.Know.imm{}:
      K.ff(Le(By.Open.bytes(By.Know.nil{}, big, l, x => y => l => By.Code.bytes(c, big, By.Env.with(e, [x, y]), k, l)), By.Open.bytes(By.Know.imm{}, big, m, x => y => l => By.Code.bytes(c, big, By.Env.with(f, [x, y]), j, l))), h)
    case By.Know.imm{} By.Know.at{+w}:
      +o = By.Two(big, 24n, 52n)
      +p = Nat.double(By.Know.bytes(By.Know.imm{}, big))
      +q = Nat.double(By.Know.bytes(By.Know.at{w}, big))
      +r = By.Code.bytes(c, big, By.Env.with(e, [By.Know.head(big), By.Know.tail()]), k, False{})
      +s = By.Code.bytes(c, big, By.Env.with(f, [By.Know.head(big), By.Know.tail()]), j, False{})
      Li.lin([By.Late(l, big), By.Late(m, big), p, q, r, s, o], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{5n}}}}, {==}, (late.le(l, m, big, hl), (double.le(By.Know.bytes(By.Know.imm{}, big), By.Know.bytes(By.Know.at{w}, big), bytes.le(By.Know.imm{}, By.Know.at{w}, big, h)), (ih(By.Know.head(big), By.Know.tail(), By.Know.head(big), By.Know.tail(), False{}, False{}, refl(By.Know.head(big), big), refl(By.Know.tail(), big), {==}, {==}), {==}))))
    case By.Know.imm{} By.Know.list{+d, +g}:
      K.ff(Le(By.Open.bytes(By.Know.imm{}, big, l, x => y => l => By.Code.bytes(c, big, By.Env.with(e, [x, y]), k, l)), By.Open.bytes(By.Know.list{d, g}, big, m, x => y => l => By.Code.bytes(c, big, By.Env.with(f, [x, y]), j, l))), h)
    case By.Know.imm{} By.Know.lab{}:
      K.ff(Le(By.Open.bytes(By.Know.imm{}, big, l, x => y => l => By.Code.bytes(c, big, By.Env.with(e, [x, y]), k, l)), By.Open.bytes(By.Know.lab{}, big, m, x => y => l => By.Code.bytes(c, big, By.Env.with(f, [x, y]), j, l))), h)
    case By.Know.imm{} By.Know.nil{}:
      K.ff(Le(By.Open.bytes(By.Know.imm{}, big, l, x => y => l => By.Code.bytes(c, big, By.Env.with(e, [x, y]), k, l)), By.Open.bytes(By.Know.nil{}, big, m, x => y => l => By.Code.bytes(c, big, By.Env.with(f, [x, y]), j, l))), h)
    case By.Know.imm{} By.Know.imm{}:
      +o = By.Two(big, 24n, 52n)
      +p = Nat.double(By.Know.bytes(By.Know.imm{}, big))
      +q = Nat.double(By.Know.bytes(By.Know.imm{}, big))
      +r = By.Code.bytes(c, big, By.Env.with(e, [By.Know.head(big), By.Know.tail()]), k, False{})
      +s = By.Code.bytes(c, big, By.Env.with(f, [By.Know.head(big), By.Know.tail()]), j, False{})
      Li.lin([By.Late(l, big), By.Late(m, big), p, q, r, s, o], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{5n}}}}, {==}, (late.le(l, m, big, hl), (double.le(By.Know.bytes(By.Know.imm{}, big), By.Know.bytes(By.Know.imm{}, big), bytes.le(By.Know.imm{}, By.Know.imm{}, big, {==})), (ih(By.Know.head(big), By.Know.tail(), By.Know.head(big), By.Know.tail(), False{}, False{}, refl(By.Know.head(big), big), refl(By.Know.tail(), big), {==}, {==}), {==}))))

def mat.le(x: By.Know, y: By.Know, +big: Bool, +l: Bool, +m: Bool, +a: Nat, +a2: Nat, +b: Nat, +b2: Nat, h: Below(x, y, big), hl: implies(l, m), +ha: Le(a, a2), +hb: Le(b, b2)) -> Le(By.Mat.bytes(x, big, l, a, b), By.Mat.bytes(y, big, m, a2, b2)):
  match x y:
    case By.Know.at{+v} By.Know.at{+w}:
      +o = By.Two(big, 28n, 32n)
      +tm = Nat.double(By.Late(m, big))
      +q = Nat.double(By.Know.bytes(By.Know.at{w}, big))
      +tl = Nat.double(By.Late(l, big))
      +p = Nat.double(By.Know.bytes(By.Know.at{v}, big))
      Li.lin([tl, tm, p, q, a, a2, b, b2, o], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.v{7n}}], Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{6n}}}}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{7n}}}}}, {==}, (double.le(By.Late(l, big), By.Late(m, big), late.le(l, m, big, hl)), (double.le(By.Know.bytes(By.Know.at{v}, big), By.Know.bytes(By.Know.at{w}, big), bytes.le(By.Know.at{v}, By.Know.at{w}, big, h)), (ha, (hb, {==})))))
    case By.Know.at{+v} By.Know.list{+y1, +y2}:
      K.ff(Le(By.Mat.bytes(By.Know.at{v}, big, l, a, b), By.Mat.bytes(By.Know.list{y1, y2}, big, m, a2, b2)), h)
    case By.Know.at{+v} By.Know.lab{}:
      K.ff(Le(By.Mat.bytes(By.Know.at{v}, big, l, a, b), By.Mat.bytes(By.Know.lab{}, big, m, a2, b2)), h)
    case By.Know.at{+v} By.Know.nil{}:
      K.ff(Le(By.Mat.bytes(By.Know.at{v}, big, l, a, b), By.Mat.bytes(By.Know.nil{}, big, m, a2, b2)), h)
    case By.Know.at{+v} By.Know.imm{}:
      K.ff(Le(By.Mat.bytes(By.Know.at{v}, big, l, a, b), By.Mat.bytes(By.Know.imm{}, big, m, a2, b2)), h)
    case By.Know.list{+x1, +x2} By.Know.at{+w}:
      +o = By.Two(big, 28n, 32n)
      +tm = Nat.double(By.Late(m, big))
      +q = Nat.double(By.Know.bytes(By.Know.at{w}, big))
      +tl = Nat.double(By.Late(l, big))
      +p = Nat.double(By.Know.bytes(By.Know.list{x1, x2}, big))
      Li.lin([tl, tm, p, q, a, a2, b, b2, o], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.v{7n}}], Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{6n}}}}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{7n}}}}}, {==}, (double.le(By.Late(l, big), By.Late(m, big), late.le(l, m, big, hl)), (double.le(By.Know.bytes(By.Know.list{x1, x2}, big), By.Know.bytes(By.Know.at{w}, big), bytes.le(By.Know.list{x1, x2}, By.Know.at{w}, big, h)), (ha, (hb, {==})))))
    case By.Know.list{+x1, +x2} By.Know.list{+y1, +y2}:
      +o = By.Two(big, 28n, 32n)
      +tm = Nat.double(By.Late(m, big))
      +q = Nat.double(By.Know.bytes(By.Know.list{y1, y2}, big))
      +tl = Nat.double(By.Late(l, big))
      +p = Nat.double(By.Know.bytes(By.Know.list{x1, x2}, big))
      Li.lin([tl, tm, p, q, a, a2, b, b2, o], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.v{7n}}], Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{6n}}}}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{7n}}}}}, {==}, (double.le(By.Late(l, big), By.Late(m, big), late.le(l, m, big, hl)), (double.le(By.Know.bytes(By.Know.list{x1, x2}, big), By.Know.bytes(By.Know.list{y1, y2}, big), bytes.le(By.Know.list{x1, x2}, By.Know.list{y1, y2}, big, h)), (ha, (hb, {==})))))
    case By.Know.list{+x1, +x2} By.Know.lab{}:
      K.ff(Le(By.Mat.bytes(By.Know.list{x1, x2}, big, l, a, b), By.Mat.bytes(By.Know.lab{}, big, m, a2, b2)), h)
    case By.Know.list{+x1, +x2} By.Know.nil{}:
      K.ff(Le(By.Mat.bytes(By.Know.list{x1, x2}, big, l, a, b), By.Mat.bytes(By.Know.nil{}, big, m, a2, b2)), h)
    case By.Know.list{+x1, +x2} By.Know.imm{}:
      K.ff(Le(By.Mat.bytes(By.Know.list{x1, x2}, big, l, a, b), By.Mat.bytes(By.Know.imm{}, big, m, a2, b2)), h)
    case By.Know.lab{} By.Know.at{+w}:
      +o = By.Two(big, 28n, 32n)
      +tm = Nat.double(By.Late(m, big))
      +q = Nat.double(By.Know.bytes(By.Know.at{w}, big))
      A.max.le(a, b, Nat.add(o, Nat.add(tm, Nat.add(q, Nat.add(a2, b2)))), Li.lin([a, a2, o, tm, q, b2], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{5n}}}}}, {==}, (ha, {==})), Li.lin([b, b2, o, tm, q, a2], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{1n}}}}}, {==}, (hb, {==})))
    case By.Know.lab{} By.Know.list{+y1, +y2}:
      K.ff(Le(By.Mat.bytes(By.Know.lab{}, big, l, a, b), By.Mat.bytes(By.Know.list{y1, y2}, big, m, a2, b2)), h)
    case By.Know.lab{} By.Know.lab{}:
      A.max.two(a, b, a2, b2, ha, hb)
    case By.Know.lab{} By.Know.nil{}:
      K.ff(Le(By.Mat.bytes(By.Know.lab{}, big, l, a, b), By.Mat.bytes(By.Know.nil{}, big, m, a2, b2)), h)
    case By.Know.lab{} By.Know.imm{}:
      K.ff(Le(By.Mat.bytes(By.Know.lab{}, big, l, a, b), By.Mat.bytes(By.Know.imm{}, big, m, a2, b2)), h)
    case By.Know.nil{} By.Know.at{+w}:
      +o = By.Two(big, 28n, 32n)
      +tm = Nat.double(By.Late(m, big))
      +q = Nat.double(By.Know.bytes(By.Know.at{w}, big))
      +tl = Nat.double(By.Late(l, big))
      +p = Nat.double(By.Know.bytes(By.Know.nil{}, big))
      Li.lin([tl, tm, p, q, a, a2, b, b2, o], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.v{7n}}], Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{6n}}}}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{7n}}}}}, {==}, (double.le(By.Late(l, big), By.Late(m, big), late.le(l, m, big, hl)), (double.le(By.Know.bytes(By.Know.nil{}, big), By.Know.bytes(By.Know.at{w}, big), bytes.le(By.Know.nil{}, By.Know.at{w}, big, h)), (ha, (hb, {==})))))
    case By.Know.nil{} By.Know.list{+y1, +y2}:
      K.ff(Le(By.Mat.bytes(By.Know.nil{}, big, l, a, b), By.Mat.bytes(By.Know.list{y1, y2}, big, m, a2, b2)), h)
    case By.Know.nil{} By.Know.lab{}:
      K.ff(Le(By.Mat.bytes(By.Know.nil{}, big, l, a, b), By.Mat.bytes(By.Know.lab{}, big, m, a2, b2)), h)
    case By.Know.nil{} By.Know.nil{}:
      +o = By.Two(big, 28n, 32n)
      +tm = Nat.double(By.Late(m, big))
      +q = Nat.double(By.Know.bytes(By.Know.nil{}, big))
      +tl = Nat.double(By.Late(l, big))
      +p = Nat.double(By.Know.bytes(By.Know.nil{}, big))
      Li.lin([tl, tm, p, q, a, a2, b, b2, o], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.v{7n}}], Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{6n}}}}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{7n}}}}}, {==}, (double.le(By.Late(l, big), By.Late(m, big), late.le(l, m, big, hl)), (double.le(By.Know.bytes(By.Know.nil{}, big), By.Know.bytes(By.Know.nil{}, big), bytes.le(By.Know.nil{}, By.Know.nil{}, big, {==})), (ha, (hb, {==})))))
    case By.Know.nil{} By.Know.imm{}:
      K.ff(Le(By.Mat.bytes(By.Know.nil{}, big, l, a, b), By.Mat.bytes(By.Know.imm{}, big, m, a2, b2)), h)
    case By.Know.imm{} By.Know.at{+w}:
      +o = By.Two(big, 28n, 32n)
      +tm = Nat.double(By.Late(m, big))
      +q = Nat.double(By.Know.bytes(By.Know.at{w}, big))
      +tl = Nat.double(By.Late(l, big))
      +p = Nat.double(By.Know.bytes(By.Know.imm{}, big))
      Li.lin([tl, tm, p, q, a, a2, b, b2, o], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.v{7n}}], Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{6n}}}}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{7n}}}}}, {==}, (double.le(By.Late(l, big), By.Late(m, big), late.le(l, m, big, hl)), (double.le(By.Know.bytes(By.Know.imm{}, big), By.Know.bytes(By.Know.at{w}, big), bytes.le(By.Know.imm{}, By.Know.at{w}, big, h)), (ha, (hb, {==})))))
    case By.Know.imm{} By.Know.list{+y1, +y2}:
      K.ff(Le(By.Mat.bytes(By.Know.imm{}, big, l, a, b), By.Mat.bytes(By.Know.list{y1, y2}, big, m, a2, b2)), h)
    case By.Know.imm{} By.Know.lab{}:
      K.ff(Le(By.Mat.bytes(By.Know.imm{}, big, l, a, b), By.Mat.bytes(By.Know.lab{}, big, m, a2, b2)), h)
    case By.Know.imm{} By.Know.nil{}:
      K.ff(Le(By.Mat.bytes(By.Know.imm{}, big, l, a, b), By.Mat.bytes(By.Know.nil{}, big, m, a2, b2)), h)
    case By.Know.imm{} By.Know.imm{}:
      +o = By.Two(big, 28n, 32n)
      +tm = Nat.double(By.Late(m, big))
      +q = Nat.double(By.Know.bytes(By.Know.imm{}, big))
      +tl = Nat.double(By.Late(l, big))
      +p = Nat.double(By.Know.bytes(By.Know.imm{}, big))
      Li.lin([tl, tm, p, q, a, a2, b, b2, o], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.v{7n}}], Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{6n}}}}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{7n}}}}}, {==}, (double.le(By.Late(l, big), By.Late(m, big), late.le(l, m, big, hl)), (double.le(By.Know.bytes(By.Know.imm{}, big), By.Know.bytes(By.Know.imm{}, big), bytes.le(By.Know.imm{}, By.Know.imm{}, big, {==})), (ha, (hb, {==})))))

def more.le(x: By.Know, y: By.Know, +big: Bool, +l: Bool, +m: Bool, +a: Nat, +a2: Nat, +b: Nat, +b2: Nat, h: Below(x, y, big), hl: implies(l, m), +ha: Le(a, a2), +hb: Le(b, b2)) -> Le(By.More.bytes(x, big, l, a, b), By.More.bytes(y, big, m, a2, b2)):
  match x y:
    case By.Know.at{+v} By.Know.at{+w}:
      +q = By.Know.bytes(By.Know.at{w}, big)
      +p = By.Know.bytes(By.Know.at{v}, big)
      Li.lin([By.Late(l, big), By.Late(m, big), p, q, a, a2, b, b2], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.v{7n}}], Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{6n}}}}}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{7n}}}}}, {==}, (late.le(l, m, big, hl), (bytes.le(By.Know.at{v}, By.Know.at{w}, big, h), (ha, (hb, {==})))))
    case By.Know.at{+v} By.Know.list{+y1, +y2}:
      K.ff(Le(By.More.bytes(By.Know.at{v}, big, l, a, b), By.More.bytes(By.Know.list{y1, y2}, big, m, a2, b2)), h)
    case By.Know.at{+v} By.Know.lab{}:
      K.ff(Le(By.More.bytes(By.Know.at{v}, big, l, a, b), By.More.bytes(By.Know.lab{}, big, m, a2, b2)), h)
    case By.Know.at{+v} By.Know.nil{}:
      K.ff(Le(By.More.bytes(By.Know.at{v}, big, l, a, b), By.More.bytes(By.Know.nil{}, big, m, a2, b2)), h)
    case By.Know.at{+v} By.Know.imm{}:
      K.ff(Le(By.More.bytes(By.Know.at{v}, big, l, a, b), By.More.bytes(By.Know.imm{}, big, m, a2, b2)), h)
    case By.Know.list{+x1, +x2} By.Know.at{+w}:
      +q = By.Know.bytes(By.Know.at{w}, big)
      Li.lin([a, a2, By.Late(m, big), q, b2], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}}}, {==}, (ha, {==}))
    case By.Know.list{+x1, +x2} By.Know.list{+y1, +y2}:
      ha
    case By.Know.list{+x1, +x2} By.Know.lab{}:
      K.ff(Le(By.More.bytes(By.Know.list{x1, x2}, big, l, a, b), By.More.bytes(By.Know.lab{}, big, m, a2, b2)), h)
    case By.Know.list{+x1, +x2} By.Know.nil{}:
      K.ff(Le(By.More.bytes(By.Know.list{x1, x2}, big, l, a, b), By.More.bytes(By.Know.nil{}, big, m, a2, b2)), h)
    case By.Know.list{+x1, +x2} By.Know.imm{}:
      K.ff(Le(By.More.bytes(By.Know.list{x1, x2}, big, l, a, b), By.More.bytes(By.Know.imm{}, big, m, a2, b2)), h)
    case By.Know.lab{} By.Know.at{+w}:
      +q = By.Know.bytes(By.Know.at{w}, big)
      +p = By.Know.bytes(By.Know.lab{}, big)
      Li.lin([By.Late(l, big), By.Late(m, big), p, q, a, a2, b, b2], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.v{7n}}], Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{6n}}}}}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{7n}}}}}, {==}, (late.le(l, m, big, hl), (bytes.le(By.Know.lab{}, By.Know.at{w}, big, h), (ha, (hb, {==})))))
    case By.Know.lab{} By.Know.list{+y1, +y2}:
      K.ff(Le(By.More.bytes(By.Know.lab{}, big, l, a, b), By.More.bytes(By.Know.list{y1, y2}, big, m, a2, b2)), h)
    case By.Know.lab{} By.Know.lab{}:
      +q = By.Know.bytes(By.Know.lab{}, big)
      +p = By.Know.bytes(By.Know.lab{}, big)
      Li.lin([By.Late(l, big), By.Late(m, big), p, q, a, a2, b, b2], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.v{7n}}], Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{6n}}}}}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{7n}}}}}, {==}, (late.le(l, m, big, hl), (bytes.le(By.Know.lab{}, By.Know.lab{}, big, {==}), (ha, (hb, {==})))))
    case By.Know.lab{} By.Know.nil{}:
      K.ff(Le(By.More.bytes(By.Know.lab{}, big, l, a, b), By.More.bytes(By.Know.nil{}, big, m, a2, b2)), h)
    case By.Know.lab{} By.Know.imm{}:
      K.ff(Le(By.More.bytes(By.Know.lab{}, big, l, a, b), By.More.bytes(By.Know.imm{}, big, m, a2, b2)), h)
    case By.Know.nil{} By.Know.at{+w}:
      +q = By.Know.bytes(By.Know.at{w}, big)
      Li.lin([b, b2, By.Late(m, big), q, a2], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}}}, {==}, (hb, {==}))
    case By.Know.nil{} By.Know.list{+y1, +y2}:
      K.ff(Le(By.More.bytes(By.Know.nil{}, big, l, a, b), By.More.bytes(By.Know.list{y1, y2}, big, m, a2, b2)), h)
    case By.Know.nil{} By.Know.lab{}:
      K.ff(Le(By.More.bytes(By.Know.nil{}, big, l, a, b), By.More.bytes(By.Know.lab{}, big, m, a2, b2)), h)
    case By.Know.nil{} By.Know.nil{}:
      hb
    case By.Know.nil{} By.Know.imm{}:
      K.ff(Le(By.More.bytes(By.Know.nil{}, big, l, a, b), By.More.bytes(By.Know.imm{}, big, m, a2, b2)), h)
    case By.Know.imm{} By.Know.at{+w}:
      +q = By.Know.bytes(By.Know.at{w}, big)
      +p = By.Know.bytes(By.Know.imm{}, big)
      Li.lin([By.Late(l, big), By.Late(m, big), p, q, a, a2, b, b2], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.v{7n}}], Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{6n}}}}}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{7n}}}}}, {==}, (late.le(l, m, big, hl), (bytes.le(By.Know.imm{}, By.Know.at{w}, big, h), (ha, (hb, {==})))))
    case By.Know.imm{} By.Know.list{+y1, +y2}:
      K.ff(Le(By.More.bytes(By.Know.imm{}, big, l, a, b), By.More.bytes(By.Know.list{y1, y2}, big, m, a2, b2)), h)
    case By.Know.imm{} By.Know.lab{}:
      K.ff(Le(By.More.bytes(By.Know.imm{}, big, l, a, b), By.More.bytes(By.Know.lab{}, big, m, a2, b2)), h)
    case By.Know.imm{} By.Know.nil{}:
      K.ff(Le(By.More.bytes(By.Know.imm{}, big, l, a, b), By.More.bytes(By.Know.nil{}, big, m, a2, b2)), h)
    case By.Know.imm{} By.Know.imm{}:
      +q = By.Know.bytes(By.Know.imm{}, big)
      +p = By.Know.bytes(By.Know.imm{}, big)
      Li.lin([By.Late(l, big), By.Late(m, big), p, q, a, a2, b, b2], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.v{7n}}], Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{6n}}}}}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{7n}}}}}, {==}, (late.le(l, m, big, hl), (bytes.le(By.Know.imm{}, By.Know.imm{}, big, {==}), (ha, (hb, {==})))))

# a function or a thunk, which is given back at once
def ret.of(c: Cd.Code, -P: Cd.Code -> Data, h: Ok(By.Code.is_ret(c)), g: @+a: Cd.Atom -> P(Cd.Code.ret{a})) -> P(c):
  match c:
    case Cd.Code.ret{+a}:
      g(a)
    case Cd.Code.lit{+zv}:
      K.ff(P(Cd.Code.lit{zv}), h)
    case Cd.Code.eval{+za}:
      K.ff(P(Cd.Code.eval{za}), h)
    case Cd.Code.app{+zd, +zf, +zx}:
      K.ff(P(Cd.Code.app{zd, zf, zx}), h)
    case Cd.Code.apply{+zt, +zf, +zp}:
      K.ff(P(Cd.Code.apply{zt, zf, zp}), h)
    case Cd.Code.call{+zkey, +zas}:
      K.ff(P(Cd.Code.call{zkey, zas}), h)
    case Cd.Code.jump{+zkey}:
      K.ff(P(Cd.Code.jump{zkey}), h)
    case Cd.Code.push{+zf, +zas, +zc}:
      K.ff(P(Cd.Code.push{zf, zas, zc}), h)
    case Cd.Code.tup{+zq, +za, +zb, +zc}:
      K.ff(P(Cd.Code.tup{zq, za, zb, zc}), h)
    case Cd.Code.con{+za, +zb, +zc}:
      K.ff(P(Cd.Code.con{za, zb, zc}), h)
    case Cd.Code.clo{+zd, +zf, +zas, +zc}:
      K.ff(P(Cd.Code.clo{zd, zf, zas, zc}), h)
    case Cd.Code.exp{+zf, +zas, +zc}:
      K.ff(P(Cd.Code.exp{zf, zas, zc}), h)
    case Cd.Code.pap{+zkey, +zd, +za, +zc}:
      K.ff(P(Cd.Code.pap{zkey, zd, za, zc}), h)
    case Cd.Code.open{+za, +zc}:
      K.ff(P(Cd.Code.open{za, zc}), h)
    case Cd.Code.split{+zd, +za, +zc}:
      K.ff(P(Cd.Code.split{zd, za, zc}), h)
    case Cd.Code.unpair{+za, +zc}:
      K.ff(P(Cd.Code.unpair{za, zc}), h)
    case Cd.Code.data{+za, +zc}:
      K.ff(P(Cd.Code.data{za, zc}), h)
    case Cd.Code.mat{+za, +zkey, +zh, +zm}:
      K.ff(P(Cd.Code.mat{za, zkey, zh, zm}), h)
    case Cd.Code.case{+za, +zkey, +zn, +zh, +zm}:
      K.ff(P(Cd.Code.case{za, zkey, zn, zh, zm}), h)
    case Cd.Code.rfl{+za, +zc}:
      K.ff(P(Cd.Code.rfl{za, zc}), h)
    case Cd.Code.min{+za, +zb}:
      K.ff(P(Cd.Code.min{za, zb}), h)
    case Cd.Code.cut{+zas, +zc}:
      K.ff(P(Cd.Code.cut{zas, zc}), h)
    case Cd.Code.more{+za, +zh, +zm}:
      K.ff(P(Cd.Code.more{za, zh, zm}), h)
    case Cd.Code.stuck{}:
      K.ff(P(Cd.Code.stuck{}), h)

# the atom of a value that captures nothing is a constant of at most 8 bytes
def last.or(e: List<&2, By.Know>, f: List<&2, By.Know>, i: Nat, +z: By.Know, +big: Bool, h: All(e, f, big)) ->
  Le(By.Know.bytes(By.Know.or(List.get(&2, By.Know, By.Env.with(e, [By.Know.imm{}]), i)), big), Nat.add(8n, By.Know.bytes(By.Know.or(List.get(&2, By.Know, By.Env.with(f, [z]), i)), big))):
  match e f i:
    case Nil{} Nil{} 0n:
      K.le.add(8n, By.Know.bytes(z, big))
    case Nil{} Nil{} 1n+_:
      {==}
    case Con{+x, _} Con{+y, _} 0n:
      (h1, _) = h
      +p = By.Know.bytes(x, big)
      +q = By.Know.bytes(y, big)
      Li.lin([p, q], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{1n}}, {==}, (bytes.le(x, y, big, h1), {==}))
    case Con{_, +r} Con{_, +s} 1n+(+j):
      (_, h2) = h
      last.or(r, s, j, z, big, h2)
    case Nil{} Con{+y, +s} +j:
      K.ff(Le(By.Know.bytes(By.Know.or(List.get(&2, By.Know, By.Env.with(Nil{}, [By.Know.imm{}]), j)), big), Nat.add(8n, By.Know.bytes(By.Know.or(List.get(&2, By.Know, By.Env.with(Con{y, s}, [z]), j)), big))), h)
    case Con{+x, +r} Nil{} +j:
      K.ff(Le(By.Know.bytes(By.Know.or(List.get(&2, By.Know, By.Env.with(Con{x, r}, [By.Know.imm{}]), j)), big), Nat.add(8n, By.Know.bytes(By.Know.or(List.get(&2, By.Know, By.Env.with(Nil{}, [z]), j)), big))), h)

def last.le(a: Cd.Atom, +e: List<&2, By.Know>, +f: List<&2, By.Know>, +z: By.Know, +big: Bool, h: All(e, f, big)) -> Le(By.Atom.bytes(a, By.Env.with(e, [By.Know.imm{}]), big), Nat.add(8n, By.Atom.bytes(a, By.Env.with(f, [z]), big))):
  match a:
    case Cd.Atom.loc{+i}:
      last.or(e, f, i, z, big, h)
    case Cd.Atom.lab{_}:
      {==}
    case Cd.Atom.nil{}:
      {==}
    case Cd.Atom.rfl{}:
      {==}
    case Cd.Atom.opq{}:
      {==}
    case Cd.Atom.glo{_}:
      {==}
    case Cd.Atom.bad{}:
      {==}

# what is held, and then the ret
def Held(+xs: List<&2, By.Know>, big: Bool, a: Cd.Atom, e: List<&2, By.Know>, k: Nat, l: Bool) -> Nat:
  +n = By.Caps.count(xs)
  +b = {big : Bool}
  Nat.add(By.Hold.bytes(n, b, xs), By.Code.bytes(Cd.Code.ret{a}, b, By.Env.with(e, [By.Hold.know(n, b)]), k, By.Hold.late(n, l)))

def held.ret(+z: Nat, +z2: Nat, +a: Cd.Atom, +e: List<&2, By.Know>, +f: List<&2, By.Know>, +w: By.Know, +big: Bool, +k: Nat, +j: Nat, +l: Bool, +m: Bool, +h: All(e, f, big), +hk: Le(k, j), hl: implies(l, m), hz: Le(z, z2)) ->
  Le(Nat.add(z, By.Code.bytes(Cd.Code.ret{a}, big, By.Env.with(e, [w]), k, l)), Nat.add(z2, By.Code.bytes(Cd.Code.ret{a}, big, By.Env.with(f, [w]), j, m))):
  +o = By.Two(big, 12n, 16n)
  +p = By.Atom.bytes(a, By.Env.with(e, [w]), big)
  +q = By.Atom.bytes(a, By.Env.with(f, [w]), big)
  Li.lin([z, z2, By.Late(l, big), By.Late(m, big), Nat.double(k), Nat.double(j), p, q, o], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.v{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{6n}}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{7n}}}}}, {==}, (hz, (late.le(l, m, big, hl), (double.le(k, j, hk), (atom.le(a, By.Env.with(e, [w]), By.Env.with(f, [w]), big, with.le(e, f, [w], [w], big, h, (refl(w, big), {==}))), {==})))))

# a constant on the left, and a captured value on the right
def held.imm(big: Bool, +v: Nat, +a: Cd.Atom, +e: List<&2, By.Know>, +f: List<&2, By.Know>, +k: Nat, +j: Nat, l: Bool, +h: All(e, f, big), +hk: Le(k, j)) ->
  Le(By.Code.bytes(Cd.Code.ret{a}, big, By.Env.with(e, [By.Know.imm{}]), k, l), Nat.add(Nat.add(By.Two(big, 28n, 45n), Nat.add(By.Two(big, 7n, 14n), Nat.add(v, 0n))), By.Code.bytes(Cd.Code.ret{a}, big, By.Env.with(f, [By.Know.loc(big)]), j, True{}))):
  match big l:
    case False{} False{}:
      +p = By.Atom.bytes(a, By.Env.with(e, [By.Know.imm{}]), False{})
      +q = By.Atom.bytes(a, By.Env.with(f, [By.Know.loc(False{})]), False{})
      Li.lin([Nat.double(k), Nat.double(j), p, q, v], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}}}, {==}, (double.le(k, j, hk), (last.le(a, e, f, By.Know.loc(False{}), False{}, h), {==})))
    case False{} True{}:
      +p = By.Atom.bytes(a, By.Env.with(e, [By.Know.imm{}]), False{})
      +q = By.Atom.bytes(a, By.Env.with(f, [By.Know.loc(False{})]), False{})
      Li.lin([Nat.double(k), Nat.double(j), p, q, v], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}}}, {==}, (double.le(k, j, hk), (last.le(a, e, f, By.Know.loc(False{}), False{}, h), {==})))
    case True{} False{}:
      +p = By.Atom.bytes(a, By.Env.with(e, [By.Know.imm{}]), True{})
      +q = By.Atom.bytes(a, By.Env.with(f, [By.Know.loc(True{})]), True{})
      Li.lin([Nat.double(k), Nat.double(j), p, q, v], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{45n}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}}}, {==}, (double.le(k, j, hk), (last.le(a, e, f, By.Know.loc(True{}), True{}, h), {==})))
    case True{} True{}:
      +p = By.Atom.bytes(a, By.Env.with(e, [By.Know.imm{}]), True{})
      +q = By.Atom.bytes(a, By.Env.with(f, [By.Know.loc(True{})]), True{})
      Li.lin([Nat.double(k), Nat.double(j), p, q, v], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{45n}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}}}, {==}, (double.le(k, j, hk), (last.le(a, e, f, By.Know.loc(True{}), True{}, h), {==})))

def no.lt(n: Nat, -G: Data, h: Ok(Nat.is_lt(n, 0n))) -> G:
  match n:
    case 0n:
      K.ff(G, h)
    case 1n+_:
      K.ff(G, h)

def held.le(xs: List<&2, By.Know>, ys: List<&2, By.Know>, +big: Bool, +a: Cd.Atom, +e: List<&2, By.Know>, +f: List<&2, By.Know>, +k: Nat, +j: Nat, +l: Bool, +m: Bool, +hx: All(xs, ys, big), one: Ok(Nat.is_lt(List.length(&2, By.Know, xs), 2n)), +h: All(e, f, big), +hk: Le(k, j), +hl: implies(l, m)) ->
  Le(Held(xs, big, a, e, k, l), Held(ys, big, a, f, j, m)):
  match xs ys:
    case Nil{} Nil{}:
      held.ret(0n, 0n, a, e, f, By.Know.imm{}, big, k, j, l, m, h, hk, hl, {==})
    case Nil{} Con{+y, +s}:
      K.ff(Le(Held(Nil{}, big, a, e, k, l), Held(Con{y, s}, big, a, f, j, m)), hx)
    case Con{+x, +r} Nil{}:
      K.ff(Le(Held(Con{x, r}, big, a, e, k, l), Held(Nil{}, big, a, f, j, m)), hx)
    case Con{+x1, Con{+x2, +r}} Con{+y, +s}:
      no.lt(List.length(&2, By.Know, r), Le(Held(Con{x1, Con{x2, r}}, big, a, e, k, l), Held(Con{y, s}, big, a, f, j, m)), one)
    case Con{+x, Nil{}} Con{+y1, Con{+y2, +s}}:
      K.ff(Le(Held(Con{x, Nil{}}, big, a, e, k, l), Held(Con{y1, Con{y2, s}}, big, a, f, j, m)), K.p2.snd(Below(x, y1, big), Ok(False{}), hx))
    case Con{By.Know.at{+v}, Nil{}} Con{By.Know.at{+w}, Nil{}}:
      +t = By.Two(big, 28n, 45n)
      +p = By.Caps.bytes([By.Know.at{v}], big)
      +q = By.Caps.bytes([By.Know.at{w}], big)
      held.ret(Nat.add(t, p), Nat.add(t, q), a, e, f, By.Know.loc(big), big, k, j, True{}, True{}, h, hk, {==}, Li.lin([p, q, t], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}, {==}, (caps.bytes([By.Know.at{v}], [By.Know.at{w}], big, hx), {==})))
    case Con{By.Know.at{+v}, Nil{}} Con{By.Know.list{+y1, +y2}, Nil{}}:
      K.ff(Le(Held([By.Know.at{v}], big, a, e, k, l), Held([By.Know.list{y1, y2}], big, a, f, j, m)), K.p2.fst(Ok(False{}), Ok(True{}), hx))
    case Con{By.Know.at{+v}, Nil{}} Con{By.Know.lab{}, Nil{}}:
      K.ff(Le(Held([By.Know.at{v}], big, a, e, k, l), Held([By.Know.lab{}], big, a, f, j, m)), K.p2.fst(Ok(False{}), Ok(True{}), hx))
    case Con{By.Know.at{+v}, Nil{}} Con{By.Know.nil{}, Nil{}}:
      K.ff(Le(Held([By.Know.at{v}], big, a, e, k, l), Held([By.Know.nil{}], big, a, f, j, m)), K.p2.fst(Ok(False{}), Ok(True{}), hx))
    case Con{By.Know.at{+v}, Nil{}} Con{By.Know.imm{}, Nil{}}:
      K.ff(Le(Held([By.Know.at{v}], big, a, e, k, l), Held([By.Know.imm{}], big, a, f, j, m)), K.p2.fst(Ok(False{}), Ok(True{}), hx))
    case Con{By.Know.list{+x1, +x2}, Nil{}} Con{By.Know.at{+w}, Nil{}}:
      +t = By.Two(big, 28n, 45n)
      +p = By.Caps.bytes([By.Know.list{x1, x2}], big)
      +q = By.Caps.bytes([By.Know.at{w}], big)
      held.ret(Nat.add(t, p), Nat.add(t, q), a, e, f, By.Know.loc(big), big, k, j, True{}, True{}, h, hk, {==}, Li.lin([p, q, t], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}, {==}, (caps.bytes([By.Know.list{x1, x2}], [By.Know.at{w}], big, hx), {==})))
    case Con{By.Know.list{+x1, +x2}, Nil{}} Con{By.Know.list{+y1, +y2}, Nil{}}:
      +t = By.Two(big, 28n, 45n)
      +p = By.Caps.bytes([By.Know.list{x1, x2}], big)
      +q = By.Caps.bytes([By.Know.list{y1, y2}], big)
      held.ret(Nat.add(t, p), Nat.add(t, q), a, e, f, By.Know.loc(big), big, k, j, True{}, True{}, h, hk, {==}, Li.lin([p, q, t], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}, {==}, (caps.bytes([By.Know.list{x1, x2}], [By.Know.list{y1, y2}], big, hx), {==})))
    case Con{By.Know.list{+x1, +x2}, Nil{}} Con{By.Know.lab{}, Nil{}}:
      K.ff(Le(Held([By.Know.list{x1, x2}], big, a, e, k, l), Held([By.Know.lab{}], big, a, f, j, m)), K.p2.fst(Ok(False{}), Ok(True{}), hx))
    case Con{By.Know.list{+x1, +x2}, Nil{}} Con{By.Know.nil{}, Nil{}}:
      K.ff(Le(Held([By.Know.list{x1, x2}], big, a, e, k, l), Held([By.Know.nil{}], big, a, f, j, m)), K.p2.fst(Ok(False{}), Ok(True{}), hx))
    case Con{By.Know.list{+x1, +x2}, Nil{}} Con{By.Know.imm{}, Nil{}}:
      K.ff(Le(Held([By.Know.list{x1, x2}], big, a, e, k, l), Held([By.Know.imm{}], big, a, f, j, m)), K.p2.fst(Ok(False{}), Ok(True{}), hx))
    case Con{By.Know.lab{}, Nil{}} Con{By.Know.at{+w}, Nil{}}:
      held.imm(big, w, a, e, f, k, j, l, h, hk)
    case Con{By.Know.lab{}, Nil{}} Con{By.Know.list{+y1, +y2}, Nil{}}:
      K.ff(Le(Held([By.Know.lab{}], big, a, e, k, l), Held([By.Know.list{y1, y2}], big, a, f, j, m)), K.p2.fst(Ok(False{}), Ok(True{}), hx))
    case Con{By.Know.lab{}, Nil{}} Con{By.Know.lab{}, Nil{}}:
      held.ret(0n, 0n, a, e, f, By.Know.imm{}, big, k, j, l, m, h, hk, hl, {==})
    case Con{By.Know.lab{}, Nil{}} Con{By.Know.nil{}, Nil{}}:
      K.ff(Le(Held([By.Know.lab{}], big, a, e, k, l), Held([By.Know.nil{}], big, a, f, j, m)), K.p2.fst(Ok(False{}), Ok(True{}), hx))
    case Con{By.Know.lab{}, Nil{}} Con{By.Know.imm{}, Nil{}}:
      K.ff(Le(Held([By.Know.lab{}], big, a, e, k, l), Held([By.Know.imm{}], big, a, f, j, m)), K.p2.fst(Ok(False{}), Ok(True{}), hx))
    case Con{By.Know.nil{}, Nil{}} Con{By.Know.at{+w}, Nil{}}:
      held.imm(big, w, a, e, f, k, j, l, h, hk)
    case Con{By.Know.nil{}, Nil{}} Con{By.Know.list{+y1, +y2}, Nil{}}:
      K.ff(Le(Held([By.Know.nil{}], big, a, e, k, l), Held([By.Know.list{y1, y2}], big, a, f, j, m)), K.p2.fst(Ok(False{}), Ok(True{}), hx))
    case Con{By.Know.nil{}, Nil{}} Con{By.Know.lab{}, Nil{}}:
      K.ff(Le(Held([By.Know.nil{}], big, a, e, k, l), Held([By.Know.lab{}], big, a, f, j, m)), K.p2.fst(Ok(False{}), Ok(True{}), hx))
    case Con{By.Know.nil{}, Nil{}} Con{By.Know.nil{}, Nil{}}:
      held.ret(0n, 0n, a, e, f, By.Know.imm{}, big, k, j, l, m, h, hk, hl, {==})
    case Con{By.Know.nil{}, Nil{}} Con{By.Know.imm{}, Nil{}}:
      K.ff(Le(Held([By.Know.nil{}], big, a, e, k, l), Held([By.Know.imm{}], big, a, f, j, m)), K.p2.fst(Ok(False{}), Ok(True{}), hx))
    case Con{By.Know.imm{}, Nil{}} Con{By.Know.at{+w}, Nil{}}:
      held.imm(big, w, a, e, f, k, j, l, h, hk)
    case Con{By.Know.imm{}, Nil{}} Con{By.Know.list{+y1, +y2}, Nil{}}:
      K.ff(Le(Held([By.Know.imm{}], big, a, e, k, l), Held([By.Know.list{y1, y2}], big, a, f, j, m)), K.p2.fst(Ok(False{}), Ok(True{}), hx))
    case Con{By.Know.imm{}, Nil{}} Con{By.Know.lab{}, Nil{}}:
      K.ff(Le(Held([By.Know.imm{}], big, a, e, k, l), Held([By.Know.lab{}], big, a, f, j, m)), K.p2.fst(Ok(False{}), Ok(True{}), hx))
    case Con{By.Know.imm{}, Nil{}} Con{By.Know.nil{}, Nil{}}:
      K.ff(Le(Held([By.Know.imm{}], big, a, e, k, l), Held([By.Know.nil{}], big, a, f, j, m)), K.p2.fst(Ok(False{}), Ok(True{}), hx))
    case Con{By.Know.imm{}, Nil{}} Con{By.Know.imm{}, Nil{}}:
      held.ret(0n, 0n, a, e, f, By.Know.imm{}, big, k, j, l, m, h, hk, hl, {==})

def ret.few(c: Cd.Code, h: Ok(By.Code.is_ret(c))) -> Ok(Nat.is_lt(By.Code.saves(c), 4n)):
  ret.of(c, z => Ok(Nat.is_lt(By.Code.saves(z), 4n)), h, +a => {==})

def ret.slim(c: Cd.Code, h: Ok(By.Code.is_ret(c))) -> By.Slim(c):
  ret.of(c, z => By.Slim(z), h, +a => {==})

def know.length(as: List<&2, Cd.Atom>, -e: List<&2, By.Know>) -> {List.length(&2, By.Know, By.Atoms.know(as, e)) == List.length(&2, Cd.Atom, as) : Nat}:
  match as:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, By.Know, By.Atoms.know(rest, e)), List.length(&2, Cd.Atom, rest), know.length(rest, e))

def args.le(as: List<&2, Cd.Atom>, +e: List<&2, By.Know>, +f: List<&2, By.Know>, +big: Bool, +h: All(e, f, big)) -> Le(By.Args.bytes(as, e, big), By.Args.bytes(as, f, big)):
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +o = By.Two(big, 14n, 32n)
      Li.lin([By.Atom.bytes(a, e, big), By.Atom.bytes(a, f, big), By.Args.bytes(rest, e, big), By.Args.bytes(rest, f, big), o], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}, {==}, (atom.le(a, e, f, big, h), (args.le(rest, e, f, big, h), {==})))

# the codes of the two parts of a test pay for pending cells no more often than the test
def few.l(l: Bool, +n: Nat, +a: Nat, +b: Nat, h: Few(l, Nat.add(n, Nat.add(a, b)))) -> Few(l, a):
  few.more(l, a, Nat.add(n, Nat.add(a, b)), h, g => lt.part(a, Nat.add(n, Nat.add(a, b)), 4n, Li.lin([a, n, b], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, {==}, {==}), g))

def few.r(l: Bool, +n: Nat, +a: Nat, +b: Nat, h: Few(l, Nat.add(n, Nat.add(a, b)))) -> Few(l, b):
  few.more(l, b, Nat.add(n, Nat.add(a, b)), h, g => lt.part(b, Nat.add(n, Nat.add(a, b)), 4n, Li.lin([b, n, a], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{0n}}}, {==}, {==}), g))

def few.s(l: Bool, +a: Nat, h: Few(l, 1n+a)) -> Few(l, a):
  few.more(l, a, 1n+a, h, g => lt.part(a, 1n+a, 4n, K.le.succ(a, a, K.le.refl(a)), g))

# a function or a thunk with the code f, given back by c
def hold.le(+xs: List<&2, By.Know>, +ys: List<&2, By.Know>, c: Cd.Code, +big: Bool, +e: List<&2, By.Know>, +f: List<&2, By.Know>, +k: Nat, +j: Nat, +l: Bool, +m: Bool, +b1: Nat, +b2: Nat, +hx: All(xs, ys, big), +one: Ok(Nat.is_lt(List.length(&2, By.Know, xs), 2n)), +h: All(e, f, big), +hk: Le(k, j), +hl: implies(l, m),
  r: Ok(By.Code.is_ret(c)), +hb: Le(b1, b2)) ->
  Le(Nat.add(By.Hold.bytes(By.Caps.count(xs), big, xs), Nat.add(b1, By.Code.bytes(c, big, By.Env.with(e, [By.Hold.know(By.Caps.count(xs), big)]), k, By.Hold.late(By.Caps.count(xs), l)))),
    Nat.add(By.Hold.bytes(By.Caps.count(ys), big, ys), Nat.add(b2, By.Code.bytes(c, big, By.Env.with(f, [By.Hold.know(By.Caps.count(ys), big)]), j, By.Hold.late(By.Caps.count(ys), m))))):
  match c:
    case Cd.Code.ret{+a}:
      +n = By.Caps.count(xs)
      +o = By.Caps.count(ys)
      +p = By.Hold.bytes(n, big, xs)
      +q = By.Hold.bytes(o, big, ys)
      +u = By.Code.bytes(Cd.Code.ret{a}, big, By.Env.with(e, [By.Hold.know(n, big)]), k, By.Hold.late(n, l))
      +v = By.Code.bytes(Cd.Code.ret{a}, big, By.Env.with(f, [By.Hold.know(o, big)]), j, By.Hold.late(o, m))
      Li.lin([p, u, q, v, b1, b2], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{3n}}}, {==}, (held.le(xs, ys, big, a, e, f, k, j, l, m, hx, one, h, hk, hl), (hb, {==})))
    case Cd.Code.lit{+zv}:
      K.ff(Le(Nat.add(By.Hold.bytes(By.Caps.count(xs), big, xs), Nat.add(b1, By.Code.bytes(Cd.Code.lit{zv}, big, By.Env.with(e, [By.Hold.know(By.Caps.count(xs), big)]), k, By.Hold.late(By.Caps.count(xs), l)))), Nat.add(By.Hold.bytes(By.Caps.count(ys), big, ys), Nat.add(b2, By.Code.bytes(Cd.Code.lit{zv}, big, By.Env.with(f, [By.Hold.know(By.Caps.count(ys), big)]), j, By.Hold.late(By.Caps.count(ys), m))))), r)
    case Cd.Code.eval{+za}:
      K.ff(Le(Nat.add(By.Hold.bytes(By.Caps.count(xs), big, xs), Nat.add(b1, By.Code.bytes(Cd.Code.eval{za}, big, By.Env.with(e, [By.Hold.know(By.Caps.count(xs), big)]), k, By.Hold.late(By.Caps.count(xs), l)))), Nat.add(By.Hold.bytes(By.Caps.count(ys), big, ys), Nat.add(b2, By.Code.bytes(Cd.Code.eval{za}, big, By.Env.with(f, [By.Hold.know(By.Caps.count(ys), big)]), j, By.Hold.late(By.Caps.count(ys), m))))), r)
    case Cd.Code.app{+zd, +zf, +zx}:
      K.ff(Le(Nat.add(By.Hold.bytes(By.Caps.count(xs), big, xs), Nat.add(b1, By.Code.bytes(Cd.Code.app{zd, zf, zx}, big, By.Env.with(e, [By.Hold.know(By.Caps.count(xs), big)]), k, By.Hold.late(By.Caps.count(xs), l)))), Nat.add(By.Hold.bytes(By.Caps.count(ys), big, ys), Nat.add(b2, By.Code.bytes(Cd.Code.app{zd, zf, zx}, big, By.Env.with(f, [By.Hold.know(By.Caps.count(ys), big)]), j, By.Hold.late(By.Caps.count(ys), m))))), r)
    case Cd.Code.apply{+zt, +zf, +zp}:
      K.ff(Le(Nat.add(By.Hold.bytes(By.Caps.count(xs), big, xs), Nat.add(b1, By.Code.bytes(Cd.Code.apply{zt, zf, zp}, big, By.Env.with(e, [By.Hold.know(By.Caps.count(xs), big)]), k, By.Hold.late(By.Caps.count(xs), l)))), Nat.add(By.Hold.bytes(By.Caps.count(ys), big, ys), Nat.add(b2, By.Code.bytes(Cd.Code.apply{zt, zf, zp}, big, By.Env.with(f, [By.Hold.know(By.Caps.count(ys), big)]), j, By.Hold.late(By.Caps.count(ys), m))))), r)
    case Cd.Code.call{+zkey, +zas}:
      K.ff(Le(Nat.add(By.Hold.bytes(By.Caps.count(xs), big, xs), Nat.add(b1, By.Code.bytes(Cd.Code.call{zkey, zas}, big, By.Env.with(e, [By.Hold.know(By.Caps.count(xs), big)]), k, By.Hold.late(By.Caps.count(xs), l)))), Nat.add(By.Hold.bytes(By.Caps.count(ys), big, ys), Nat.add(b2, By.Code.bytes(Cd.Code.call{zkey, zas}, big, By.Env.with(f, [By.Hold.know(By.Caps.count(ys), big)]), j, By.Hold.late(By.Caps.count(ys), m))))), r)
    case Cd.Code.jump{+zkey}:
      K.ff(Le(Nat.add(By.Hold.bytes(By.Caps.count(xs), big, xs), Nat.add(b1, By.Code.bytes(Cd.Code.jump{zkey}, big, By.Env.with(e, [By.Hold.know(By.Caps.count(xs), big)]), k, By.Hold.late(By.Caps.count(xs), l)))), Nat.add(By.Hold.bytes(By.Caps.count(ys), big, ys), Nat.add(b2, By.Code.bytes(Cd.Code.jump{zkey}, big, By.Env.with(f, [By.Hold.know(By.Caps.count(ys), big)]), j, By.Hold.late(By.Caps.count(ys), m))))), r)
    case Cd.Code.push{+zf, +zas, +zc}:
      K.ff(Le(Nat.add(By.Hold.bytes(By.Caps.count(xs), big, xs), Nat.add(b1, By.Code.bytes(Cd.Code.push{zf, zas, zc}, big, By.Env.with(e, [By.Hold.know(By.Caps.count(xs), big)]), k, By.Hold.late(By.Caps.count(xs), l)))), Nat.add(By.Hold.bytes(By.Caps.count(ys), big, ys), Nat.add(b2, By.Code.bytes(Cd.Code.push{zf, zas, zc}, big, By.Env.with(f, [By.Hold.know(By.Caps.count(ys), big)]), j, By.Hold.late(By.Caps.count(ys), m))))), r)
    case Cd.Code.tup{+zq, +za, +zb, +zc}:
      K.ff(Le(Nat.add(By.Hold.bytes(By.Caps.count(xs), big, xs), Nat.add(b1, By.Code.bytes(Cd.Code.tup{zq, za, zb, zc}, big, By.Env.with(e, [By.Hold.know(By.Caps.count(xs), big)]), k, By.Hold.late(By.Caps.count(xs), l)))), Nat.add(By.Hold.bytes(By.Caps.count(ys), big, ys), Nat.add(b2, By.Code.bytes(Cd.Code.tup{zq, za, zb, zc}, big, By.Env.with(f, [By.Hold.know(By.Caps.count(ys), big)]), j, By.Hold.late(By.Caps.count(ys), m))))), r)
    case Cd.Code.con{+za, +zb, +zc}:
      K.ff(Le(Nat.add(By.Hold.bytes(By.Caps.count(xs), big, xs), Nat.add(b1, By.Code.bytes(Cd.Code.con{za, zb, zc}, big, By.Env.with(e, [By.Hold.know(By.Caps.count(xs), big)]), k, By.Hold.late(By.Caps.count(xs), l)))), Nat.add(By.Hold.bytes(By.Caps.count(ys), big, ys), Nat.add(b2, By.Code.bytes(Cd.Code.con{za, zb, zc}, big, By.Env.with(f, [By.Hold.know(By.Caps.count(ys), big)]), j, By.Hold.late(By.Caps.count(ys), m))))), r)
    case Cd.Code.clo{+zd, +zf, +zas, +zc}:
      K.ff(Le(Nat.add(By.Hold.bytes(By.Caps.count(xs), big, xs), Nat.add(b1, By.Code.bytes(Cd.Code.clo{zd, zf, zas, zc}, big, By.Env.with(e, [By.Hold.know(By.Caps.count(xs), big)]), k, By.Hold.late(By.Caps.count(xs), l)))), Nat.add(By.Hold.bytes(By.Caps.count(ys), big, ys), Nat.add(b2, By.Code.bytes(Cd.Code.clo{zd, zf, zas, zc}, big, By.Env.with(f, [By.Hold.know(By.Caps.count(ys), big)]), j, By.Hold.late(By.Caps.count(ys), m))))), r)
    case Cd.Code.exp{+zf, +zas, +zc}:
      K.ff(Le(Nat.add(By.Hold.bytes(By.Caps.count(xs), big, xs), Nat.add(b1, By.Code.bytes(Cd.Code.exp{zf, zas, zc}, big, By.Env.with(e, [By.Hold.know(By.Caps.count(xs), big)]), k, By.Hold.late(By.Caps.count(xs), l)))), Nat.add(By.Hold.bytes(By.Caps.count(ys), big, ys), Nat.add(b2, By.Code.bytes(Cd.Code.exp{zf, zas, zc}, big, By.Env.with(f, [By.Hold.know(By.Caps.count(ys), big)]), j, By.Hold.late(By.Caps.count(ys), m))))), r)
    case Cd.Code.pap{+zkey, +zd, +za, +zc}:
      K.ff(Le(Nat.add(By.Hold.bytes(By.Caps.count(xs), big, xs), Nat.add(b1, By.Code.bytes(Cd.Code.pap{zkey, zd, za, zc}, big, By.Env.with(e, [By.Hold.know(By.Caps.count(xs), big)]), k, By.Hold.late(By.Caps.count(xs), l)))), Nat.add(By.Hold.bytes(By.Caps.count(ys), big, ys), Nat.add(b2, By.Code.bytes(Cd.Code.pap{zkey, zd, za, zc}, big, By.Env.with(f, [By.Hold.know(By.Caps.count(ys), big)]), j, By.Hold.late(By.Caps.count(ys), m))))), r)
    case Cd.Code.open{+za, +zc}:
      K.ff(Le(Nat.add(By.Hold.bytes(By.Caps.count(xs), big, xs), Nat.add(b1, By.Code.bytes(Cd.Code.open{za, zc}, big, By.Env.with(e, [By.Hold.know(By.Caps.count(xs), big)]), k, By.Hold.late(By.Caps.count(xs), l)))), Nat.add(By.Hold.bytes(By.Caps.count(ys), big, ys), Nat.add(b2, By.Code.bytes(Cd.Code.open{za, zc}, big, By.Env.with(f, [By.Hold.know(By.Caps.count(ys), big)]), j, By.Hold.late(By.Caps.count(ys), m))))), r)
    case Cd.Code.split{+zd, +za, +zc}:
      K.ff(Le(Nat.add(By.Hold.bytes(By.Caps.count(xs), big, xs), Nat.add(b1, By.Code.bytes(Cd.Code.split{zd, za, zc}, big, By.Env.with(e, [By.Hold.know(By.Caps.count(xs), big)]), k, By.Hold.late(By.Caps.count(xs), l)))), Nat.add(By.Hold.bytes(By.Caps.count(ys), big, ys), Nat.add(b2, By.Code.bytes(Cd.Code.split{zd, za, zc}, big, By.Env.with(f, [By.Hold.know(By.Caps.count(ys), big)]), j, By.Hold.late(By.Caps.count(ys), m))))), r)
    case Cd.Code.unpair{+za, +zc}:
      K.ff(Le(Nat.add(By.Hold.bytes(By.Caps.count(xs), big, xs), Nat.add(b1, By.Code.bytes(Cd.Code.unpair{za, zc}, big, By.Env.with(e, [By.Hold.know(By.Caps.count(xs), big)]), k, By.Hold.late(By.Caps.count(xs), l)))), Nat.add(By.Hold.bytes(By.Caps.count(ys), big, ys), Nat.add(b2, By.Code.bytes(Cd.Code.unpair{za, zc}, big, By.Env.with(f, [By.Hold.know(By.Caps.count(ys), big)]), j, By.Hold.late(By.Caps.count(ys), m))))), r)
    case Cd.Code.data{+za, +zc}:
      K.ff(Le(Nat.add(By.Hold.bytes(By.Caps.count(xs), big, xs), Nat.add(b1, By.Code.bytes(Cd.Code.data{za, zc}, big, By.Env.with(e, [By.Hold.know(By.Caps.count(xs), big)]), k, By.Hold.late(By.Caps.count(xs), l)))), Nat.add(By.Hold.bytes(By.Caps.count(ys), big, ys), Nat.add(b2, By.Code.bytes(Cd.Code.data{za, zc}, big, By.Env.with(f, [By.Hold.know(By.Caps.count(ys), big)]), j, By.Hold.late(By.Caps.count(ys), m))))), r)
    case Cd.Code.mat{+za, +zkey, +zh, +zm}:
      K.ff(Le(Nat.add(By.Hold.bytes(By.Caps.count(xs), big, xs), Nat.add(b1, By.Code.bytes(Cd.Code.mat{za, zkey, zh, zm}, big, By.Env.with(e, [By.Hold.know(By.Caps.count(xs), big)]), k, By.Hold.late(By.Caps.count(xs), l)))), Nat.add(By.Hold.bytes(By.Caps.count(ys), big, ys), Nat.add(b2, By.Code.bytes(Cd.Code.mat{za, zkey, zh, zm}, big, By.Env.with(f, [By.Hold.know(By.Caps.count(ys), big)]), j, By.Hold.late(By.Caps.count(ys), m))))), r)
    case Cd.Code.case{+za, +zkey, +zn, +zh, +zm}:
      K.ff(Le(Nat.add(By.Hold.bytes(By.Caps.count(xs), big, xs), Nat.add(b1, By.Code.bytes(Cd.Code.case{za, zkey, zn, zh, zm}, big, By.Env.with(e, [By.Hold.know(By.Caps.count(xs), big)]), k, By.Hold.late(By.Caps.count(xs), l)))), Nat.add(By.Hold.bytes(By.Caps.count(ys), big, ys), Nat.add(b2, By.Code.bytes(Cd.Code.case{za, zkey, zn, zh, zm}, big, By.Env.with(f, [By.Hold.know(By.Caps.count(ys), big)]), j, By.Hold.late(By.Caps.count(ys), m))))), r)
    case Cd.Code.rfl{+za, +zc}:
      K.ff(Le(Nat.add(By.Hold.bytes(By.Caps.count(xs), big, xs), Nat.add(b1, By.Code.bytes(Cd.Code.rfl{za, zc}, big, By.Env.with(e, [By.Hold.know(By.Caps.count(xs), big)]), k, By.Hold.late(By.Caps.count(xs), l)))), Nat.add(By.Hold.bytes(By.Caps.count(ys), big, ys), Nat.add(b2, By.Code.bytes(Cd.Code.rfl{za, zc}, big, By.Env.with(f, [By.Hold.know(By.Caps.count(ys), big)]), j, By.Hold.late(By.Caps.count(ys), m))))), r)
    case Cd.Code.min{+za, +zb}:
      K.ff(Le(Nat.add(By.Hold.bytes(By.Caps.count(xs), big, xs), Nat.add(b1, By.Code.bytes(Cd.Code.min{za, zb}, big, By.Env.with(e, [By.Hold.know(By.Caps.count(xs), big)]), k, By.Hold.late(By.Caps.count(xs), l)))), Nat.add(By.Hold.bytes(By.Caps.count(ys), big, ys), Nat.add(b2, By.Code.bytes(Cd.Code.min{za, zb}, big, By.Env.with(f, [By.Hold.know(By.Caps.count(ys), big)]), j, By.Hold.late(By.Caps.count(ys), m))))), r)
    case Cd.Code.cut{+zas, +zc}:
      K.ff(Le(Nat.add(By.Hold.bytes(By.Caps.count(xs), big, xs), Nat.add(b1, By.Code.bytes(Cd.Code.cut{zas, zc}, big, By.Env.with(e, [By.Hold.know(By.Caps.count(xs), big)]), k, By.Hold.late(By.Caps.count(xs), l)))), Nat.add(By.Hold.bytes(By.Caps.count(ys), big, ys), Nat.add(b2, By.Code.bytes(Cd.Code.cut{zas, zc}, big, By.Env.with(f, [By.Hold.know(By.Caps.count(ys), big)]), j, By.Hold.late(By.Caps.count(ys), m))))), r)
    case Cd.Code.more{+za, +zh, +zm}:
      K.ff(Le(Nat.add(By.Hold.bytes(By.Caps.count(xs), big, xs), Nat.add(b1, By.Code.bytes(Cd.Code.more{za, zh, zm}, big, By.Env.with(e, [By.Hold.know(By.Caps.count(xs), big)]), k, By.Hold.late(By.Caps.count(xs), l)))), Nat.add(By.Hold.bytes(By.Caps.count(ys), big, ys), Nat.add(b2, By.Code.bytes(Cd.Code.more{za, zh, zm}, big, By.Env.with(f, [By.Hold.know(By.Caps.count(ys), big)]), j, By.Hold.late(By.Caps.count(ys), m))))), r)
    case Cd.Code.stuck{}:
      K.ff(Le(Nat.add(By.Hold.bytes(By.Caps.count(xs), big, xs), Nat.add(b1, By.Code.bytes(Cd.Code.stuck{}, big, By.Env.with(e, [By.Hold.know(By.Caps.count(xs), big)]), k, By.Hold.late(By.Caps.count(xs), l)))), Nat.add(By.Hold.bytes(By.Caps.count(ys), big, ys), Nat.add(b2, By.Code.bytes(Cd.Code.stuck{}, big, By.Env.with(f, [By.Hold.know(By.Caps.count(ys), big)]), j, By.Hold.late(By.Caps.count(ys), m))))), r)

# LEMMA: the count is monotone
def mono(c: Cd.Code, +big: Bool, +e: List<&2, By.Know>, +f: List<&2, By.Know>, +k: Nat, +j: Nat, +l: Bool, +m: Bool, +h: All(e, f, big), +hk: Le(k, j), +hl: implies(l, m), +hs: Few(l, By.Code.saves(c)), slim: By.Slim(c)) ->
  Le(By.Code.bytes(c, big, e, k, l), By.Code.bytes(c, big, f, j, m)):
  match c:
    case Cd.Code.stuck{}:
      Li.lin([By.Late(l, big), By.Late(m, big), By.Two(big, 6n, 10n)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}, {==}, (late.le(l, m, big, hl), {==}))
    case Cd.Code.ret{+a}:
      Li.lin([By.Late(l, big), By.Late(m, big), Nat.double(k), Nat.double(j), By.Atom.bytes(a, e, big), By.Atom.bytes(a, f, big), By.Two(big, 12n, 16n)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{5n}}}}, {==}, (late.le(l, m, big, hl), (double.le(k, j, hk), (atom.le(a, e, f, big, h), {==}))))
    case Cd.Code.lit{+v}:
      +w = Nat.mul(By.Two(big, 73n, 111n), By.Val.pairs(v))
      Li.lin([Nat.double(k), Nat.double(j), By.Two(big, 27n, 34n), w], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}, {==}, (double.le(k, j, hk), {==}))
    case Cd.Code.eval{+a}:
      Li.lin([Nat.mul(3n, By.Late(l, big)), Nat.mul(3n, By.Late(m, big)), Nat.mul(4n, k), Nat.mul(4n, j), Nat.mul(8n, By.Atom.bytes(a, e, big)), Nat.mul(8n, By.Atom.bytes(a, f, big)), By.Two(big, 62n, 74n)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{5n}}}}, {==}, (mul.le(3n, By.Late(l, big), By.Late(m, big), late.le(l, m, big, hl)), (mul.le(4n, k, j, hk), (mul.le(8n, By.Atom.bytes(a, e, big), By.Atom.bytes(a, f, big), atom.le(a, e, f, big, h)), {==}))))
    case Cd.Code.app{+d, +g, +x}:
      +o = By.Two(big, By.Two(d, 39n, 46n), By.Two(d, 47n, 54n))
      Li.lin([Nat.double(By.Late(l, big)), Nat.double(By.Late(m, big)), k, j, Nat.mul(5n, By.Atom.bytes(g, e, big)), Nat.mul(5n, By.Atom.bytes(g, f, big)), By.Atom.bytes(x, e, big), By.Atom.bytes(x, f, big), o], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.v{7n}}], Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{6n}}}}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{7n}}}}}, {==}, (double.le(By.Late(l, big), By.Late(m, big), late.le(l, m, big, hl)), (hk, (mul.le(5n, By.Atom.bytes(g, e, big), By.Atom.bytes(g, f, big), atom.le(g, e, f, big, h)), (atom.le(x, e, f, big, h), {==})))))
    case Cd.Code.apply{+t, +g, +p}:
      Li.lin([By.Late(l, big), By.Late(m, big), k, j, By.Atom.bytes(g, e, big), By.Atom.bytes(g, f, big), By.Atom.bytes(p, e, big), By.Atom.bytes(p, f, big), By.Two(big, 6n, 10n)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.v{7n}}], Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{6n}}}}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{7n}}}}}, {==}, (late.le(l, m, big, hl), (hk, (atom.le(g, e, f, big, h), (atom.le(p, e, f, big, h), {==})))))
    case Cd.Code.call{+key, +as}:
      Li.lin([By.Late(l, big), By.Late(m, big), k, j, By.Args.bytes(as, e, big), By.Args.bytes(as, f, big), By.Two(big, 16n, 20n)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{5n}}}}, {==}, (late.le(l, m, big, hl), (hk, (args.le(as, e, f, big, h), {==}))))
    case Cd.Code.jump{+key}:
      Li.lin([By.Late(l, big), By.Late(m, big), k, j, By.Two(big, 9n, 13n)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}, {==}, (late.le(l, m, big, hl), (hk, {==})))
    case Cd.Code.min{+a, +b}:
      Li.lin([By.Late(l, big), By.Late(m, big), Nat.double(k), Nat.double(j), By.Atom.bytes(a, e, big), By.Atom.bytes(a, f, big), By.Atom.bytes(b, e, big), By.Atom.bytes(b, f, big), By.Two(big, 41n, 71n)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.v{7n}}], Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{6n}}}}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{7n}}}}}, {==}, (late.le(l, m, big, hl), (double.le(k, j, hk), (atom.le(a, e, f, big, h), (atom.le(b, e, f, big, h), {==})))))
    case Cd.Code.push{+g, +as, +c}:
      (s1, s2) = slim
      (_, few) = s1
      (i0, i1) = s2
      +i = i0
      +xs = By.Atoms.know(as, e)
      +ys = By.Atoms.know(as, f)
      +xe = By.Caps.know(xs, [By.Know.at{2n}])
      +ye = By.Caps.know(ys, [By.Know.at{2n}])
      +b1 = By.Block.bytes(g, xe, 2n, 6n, By.Code.bytes(g, False{}, xe, 6n, False{}), By.Code.bytes(g, True{}, xe, 6n, False{}))
      +b2 = By.Block.bytes(g, ye, 2n, 6n, By.Code.bytes(g, False{}, ye, 6n, False{}), By.Code.bytes(g, True{}, ye, 6n, False{}))
      +hx = atoms.le(as, e, f, big, h)
      +y0 = caps.le(xs, ys, [By.Know.at{2n}], [By.Know.at{2n}], big, False{}, hx, ({==}, {==}))
      +y1 = caps.le(xs, ys, [By.Know.at{2n}], [By.Know.at{2n}], big, True{}, hx, ({==}, {==}))
      +hb = block.le(g, xe, ye, 2n, 6n, 6n, By.Code.bytes(g, False{}, xe, 6n, False{}), By.Code.bytes(g, False{}, ye, 6n, False{}), By.Code.bytes(g, True{}, xe, 6n, False{}), By.Code.bytes(g, True{}, ye, 6n, False{}), y0, K.le.refl(6n),
        mono(g, False{}, xe, ye, 6n, 6n, False{}, False{}, y0, K.le.refl(6n), {==}, {==}, i), mono(g, True{}, xe, ye, 6n, 6n, False{}, False{}, y1, K.le.refl(6n), {==}, {==}, i))
      +o = By.Two(big, 35n, 59n)
      +t = By.Two(big, 2n, 6n)
      +p = By.Caps.bytes(xs, big)
      +q = By.Caps.bytes(ys, big)
      +r = By.Code.bytes(c, big, e, t, True{})
      +s = By.Code.bytes(c, big, f, t, True{})
      Li.lin([k, j, p, q, b1, b2, r, s, o], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.v{7n}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{6n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{7n}}}, {==}, (hk, (caps.bytes(xs, ys, big, hx), (hb, (mono(c, big, e, f, t, t, True{}, True{}, h, K.le.refl(t), {==}, few, i1), {==})))))
    case Cd.Code.clo{+d, +g, +as, +c}:
      (s1, i0) = slim
      (one0, r0) = s1
      +i = i0
      +one = one0
      +xs = By.Atoms.know(as, e)
      +ys = By.Atoms.know(as, f)
      +xe = By.Caps.know(xs, [By.Know.at{2n}])
      +ye = By.Caps.know(ys, [By.Know.at{2n}])
      +b1 = By.Block.bytes(g, xe, By.Fun.words(d), 2n, By.Code.bytes(g, False{}, xe, 2n, False{}), By.Code.bytes(g, True{}, xe, 2n, False{}))
      +b2 = By.Block.bytes(g, ye, By.Fun.words(d), 2n, By.Code.bytes(g, False{}, ye, 2n, False{}), By.Code.bytes(g, True{}, ye, 2n, False{}))
      +hx = atoms.le(as, e, f, big, h)
      +y0 = caps.le(xs, ys, [By.Know.at{2n}], [By.Know.at{2n}], big, False{}, hx, ({==}, {==}))
      +y1 = caps.le(xs, ys, [By.Know.at{2n}], [By.Know.at{2n}], big, True{}, hx, ({==}, {==}))
      +hb = block.le(g, xe, ye, By.Fun.words(d), 2n, 2n, By.Code.bytes(g, False{}, xe, 2n, False{}), By.Code.bytes(g, False{}, ye, 2n, False{}), By.Code.bytes(g, True{}, xe, 2n, False{}), By.Code.bytes(g, True{}, ye, 2n, False{}), y0, K.le.refl(2n),
        mono(g, False{}, xe, ye, 2n, 2n, False{}, False{}, y0, K.le.refl(2n), {==}, {==}, i), mono(g, True{}, xe, ye, 2n, 2n, False{}, False{}, y1, K.le.refl(2n), {==}, {==}, i))
      hold.le(xs, ys, c, big, e, f, k, j, l, m, b1, b2, hx, %Equal.sym(Nat, List.length(&2, By.Know, xs), List.length(&2, Cd.Atom, as), know.length(as, e)) : Ok(Nat.is_lt(_, 2n)); one, h, hk, hl, r0, hb)
    case Cd.Code.exp{+g, +as, +c}:
      (s1, i0) = slim
      (one0, r0) = s1
      +i = i0
      +one = one0
      +xs = By.Atoms.know(as, e)
      +ys = By.Atoms.know(as, f)
      +xe = By.Caps.know(xs, Nil{})
      +ye = By.Caps.know(ys, Nil{})
      +b1 = By.Block.bytes(g, xe, 2n, 2n, By.Code.bytes(g, False{}, xe, 2n, False{}), By.Code.bytes(g, True{}, xe, 2n, False{}))
      +b2 = By.Block.bytes(g, ye, 2n, 2n, By.Code.bytes(g, False{}, ye, 2n, False{}), By.Code.bytes(g, True{}, ye, 2n, False{}))
      +hx = atoms.le(as, e, f, big, h)
      +y0 = caps.le(xs, ys, Nil{}, Nil{}, big, False{}, hx, {==})
      +y1 = caps.le(xs, ys, Nil{}, Nil{}, big, True{}, hx, {==})
      +hb = block.le(g, xe, ye, 2n, 2n, 2n, By.Code.bytes(g, False{}, xe, 2n, False{}), By.Code.bytes(g, False{}, ye, 2n, False{}), By.Code.bytes(g, True{}, xe, 2n, False{}), By.Code.bytes(g, True{}, ye, 2n, False{}), y0, K.le.refl(2n),
        mono(g, False{}, xe, ye, 2n, 2n, False{}, False{}, y0, K.le.refl(2n), {==}, {==}, i), mono(g, True{}, xe, ye, 2n, 2n, False{}, False{}, y1, K.le.refl(2n), {==}, {==}, i))
      hold.le(xs, ys, c, big, e, f, k, j, l, m, b1, b2, hx, %Equal.sym(Nat, List.length(&2, By.Know, xs), List.length(&2, Cd.Atom, as), know.length(as, e)) : Ok(Nat.is_lt(_, 2n)); one, h, hk, hl, r0, hb)
    case Cd.Code.pap{+key, +d, +a, +c}:
      +r0 = slim
      Li.lin([By.Atom.bytes(a, e, big), By.Atom.bytes(a, f, big), By.Code.bytes(c, big, By.Env.with(e, [By.Know.loc(big)]), k, True{}), By.Code.bytes(c, big, By.Env.with(f, [By.Know.loc(big)]), j, True{}), By.Two(big, 35n, 59n)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}, {==}, (atom.le(a, e, f, big, h), (mono(c, big, By.Env.with(e, [By.Know.loc(big)]), By.Env.with(f, [By.Know.loc(big)]), k, j, True{}, True{}, with.le(e, f, [By.Know.loc(big)], [By.Know.loc(big)], big, h, (refl(By.Know.loc(big), big), {==})), hk, {==}, ret.few(c, r0), ret.slim(c, r0)), {==})))
    case Cd.Code.tup{+q, +a, +b, +c}:
      +r0 = slim
      Li.lin([By.Atom.bytes(a, e, big), By.Atom.bytes(a, f, big), By.Atom.bytes(b, e, big), By.Atom.bytes(b, f, big), By.Code.bytes(c, big, By.Env.with(e, [By.Know.loc(big)]), k, True{}), By.Code.bytes(c, big, By.Env.with(f, [By.Know.loc(big)]), j, True{}), By.Two(big, 51n, 89n)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}, Li.Ex.v{5n}}}, {==}, (atom.le(a, e, f, big, h), (atom.le(b, e, f, big, h), (mono(c, big, By.Env.with(e, [By.Know.loc(big)]), By.Env.with(f, [By.Know.loc(big)]), k, j, True{}, True{}, with.le(e, f, [By.Know.loc(big)], [By.Know.loc(big)], big, h, (refl(By.Know.loc(big), big), {==})), hk, {==}, ret.few(c, r0), ret.slim(c, r0)), {==}))))
    case Cd.Code.con{+a, +b, +c}:
      Li.lin([By.Late(l, big), By.Late(m, big), By.Atom.bytes(a, e, big), By.Atom.bytes(a, f, big), By.Atom.bytes(b, e, big), By.Atom.bytes(b, f, big), By.Code.bytes(c, big, By.Env.with(e, [By.Know.list{By.Atom.know(a, e), By.Atom.know(b, e)}]), k, False{}), By.Code.bytes(c, big, By.Env.with(f, [By.Know.list{By.Atom.know(a, f), By.Atom.know(b, f)}]), j, False{}), By.Two(big, 12n, 26n)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.v{7n}}], Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}, Li.Ex.v{6n}}}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{5n}}, Li.Ex.v{7n}}}}, {==}, (late.le(l, m, big, hl), (atom.le(a, e, f, big, h), (atom.le(b, e, f, big, h), (mono(c, big, By.Env.with(e, [By.Know.list{By.Atom.know(a, e), By.Atom.know(b, e)}]), By.Env.with(f, [By.Know.list{By.Atom.know(a, f), By.Atom.know(b, f)}]), k, j, False{}, False{}, with.le(e, f, [By.Know.list{By.Atom.know(a, e), By.Atom.know(b, e)}], [By.Know.list{By.Atom.know(a, f), By.Atom.know(b, f)}], big, h, ((know.le(a, e, f, big, h), know.le(b, e, f, big, h)), {==})), hk, {==}, {==}, slim), {==})))))
    case Cd.Code.open{+a, +c}:
      +i = slim
      open.le(By.Atom.know(a, e), By.Atom.know(a, f), big, c, e, f, k, j, l, m, know.le(a, e, f, big, h), h, hl, few.max(l, By.Code.saves(c), hs),
        +x => +y => +z => +w => +u => +v => h1 => h2 => h3 => h4 => mono(c, big, By.Env.with(e, [x, y]), By.Env.with(f, [z, w]), k, j, u, v, with.le(e, f, [x, y], [z, w], big, h, (h1, (h2, {==}))), hk, h3, h4, i))
    case Cd.Code.split{+d, +a, +c}:
      Li.lin([By.Fill(l, big), By.Fill(m, big), Nat.mul(3n, By.Atom.bytes(a, e, big)), Nat.mul(3n, By.Atom.bytes(a, f, big)), By.Code.bytes(c, big, By.Env.with(e, [By.Know.load(big), By.Know.load(big)]), k, False{}), By.Code.bytes(c, big, By.Env.with(f, [By.Know.load(big), By.Know.load(big)]), j, False{}), By.Two(big, 59n, 89n)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{5n}}}}, {==}, (fill.le(l, m, big, hl), (mul.le(3n, By.Atom.bytes(a, e, big), By.Atom.bytes(a, f, big), atom.le(a, e, f, big, h)), (mono(c, big, By.Env.with(e, [By.Know.load(big), By.Know.load(big)]), By.Env.with(f, [By.Know.load(big), By.Know.load(big)]), k, j, False{}, False{}, with.le(e, f, [By.Know.load(big), By.Know.load(big)], [By.Know.load(big), By.Know.load(big)], big, h, (refl(By.Know.load(big), big), (refl(By.Know.load(big), big), {==}))), hk, {==}, {==}, slim), {==}))))
    case Cd.Code.unpair{+a, +c}:
      Li.lin([By.Fill(l, big), By.Fill(m, big), Nat.mul(3n, By.Atom.bytes(a, e, big)), Nat.mul(3n, By.Atom.bytes(a, f, big)), By.Code.bytes(c, big, By.Env.with(e, [By.Know.loc(big), By.Know.load(big), By.Know.load(big)]), k, False{}), By.Code.bytes(c, big, By.Env.with(f, [By.Know.loc(big), By.Know.load(big), By.Know.load(big)]), j, False{}), By.Two(big, 66n, 98n)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{5n}}}}, {==}, (fill.le(l, m, big, hl), (mul.le(3n, By.Atom.bytes(a, e, big), By.Atom.bytes(a, f, big), atom.le(a, e, f, big, h)), (mono(c, big, By.Env.with(e, [By.Know.loc(big), By.Know.load(big), By.Know.load(big)]), By.Env.with(f, [By.Know.loc(big), By.Know.load(big), By.Know.load(big)]), k, j, False{}, False{}, with.le(e, f, [By.Know.loc(big), By.Know.load(big), By.Know.load(big)], [By.Know.loc(big), By.Know.load(big), By.Know.load(big)], big, h, (refl(By.Know.loc(big), big), (refl(By.Know.load(big), big), (refl(By.Know.load(big), big), {==})))), hk, {==}, {==}, slim), {==}))))
    case Cd.Code.data{+a, +c}:
      Li.lin([By.Late(l, big), By.Late(m, big), By.Atom.bytes(a, e, big), By.Atom.bytes(a, f, big), By.Code.bytes(c, big, e, k, l), By.Code.bytes(c, big, f, j, m), By.Two(big, 17n, 21n)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{5n}}}}, {==}, (late.le(l, m, big, hl), (atom.le(a, e, f, big, h), (mono(c, big, e, f, k, j, l, m, h, hk, hl, few.s(l, By.Code.saves(c), hs), slim), {==}))))
    case Cd.Code.rfl{+a, +c}:
      Li.lin([By.Late(l, big), By.Late(m, big), By.Atom.bytes(a, e, big), By.Atom.bytes(a, f, big), By.Code.bytes(c, big, e, k, l), By.Code.bytes(c, big, f, j, m), By.Two(big, 18n, 22n)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{5n}}}}, {==}, (late.le(l, m, big, hl), (atom.le(a, e, f, big, h), (mono(c, big, e, f, k, j, l, m, h, hk, hl, few.s(l, By.Code.saves(c), hs), slim), {==}))))
    case Cd.Code.mat{+a, +key, +h0, +m0}:
      (i1, i2) = slim
      mat.le(By.Atom.know(a, e), By.Atom.know(a, f), big, l, m, By.Code.bytes(h0, big, e, k, l), By.Code.bytes(h0, big, f, j, m), By.Code.bytes(m0, big, e, k, l), By.Code.bytes(m0, big, f, j, m), know.le(a, e, f, big, h), hl,
        mono(h0, big, e, f, k, j, l, m, h, hk, hl, few.l(l, 2n, By.Code.saves(h0), By.Code.saves(m0), hs), i1), mono(m0, big, e, f, k, j, l, m, h, hk, hl, few.r(l, 2n, By.Code.saves(h0), By.Code.saves(m0), hs), i2))
    case Cd.Code.more{+a, +h0, +m0}:
      (i1, i2) = slim
      more.le(By.Atom.know(a, e), By.Atom.know(a, f), big, l, m, By.Code.bytes(h0, big, e, k, l), By.Code.bytes(h0, big, f, j, m), By.Code.bytes(m0, big, e, k, l), By.Code.bytes(m0, big, f, j, m), know.le(a, e, f, big, h), hl,
        mono(h0, big, e, f, k, j, l, m, h, hk, hl, few.l(l, 1n, By.Code.saves(h0), By.Code.saves(m0), hs), i1), mono(m0, big, e, f, k, j, l, m, h, hk, hl, few.r(l, 1n, By.Code.saves(h0), By.Code.saves(m0), hs), i2))
    case Cd.Code.case{+a, +key, +n, +h0, +m0}:
      (_, i0) = slim
      (i1, i2) = i0
      +w = Nat.mul(By.Two(big, 60n, 84n), n)
      Li.lin([By.Fill(l, big), By.Fill(m, big), Nat.mul(3n, By.Atom.bytes(a, e, big)), Nat.mul(3n, By.Atom.bytes(a, f, big)), By.Code.bytes(h0, big, By.Env.with(e, Con{By.Know.loc(big), By.Loads.know(n, big)}), k, False{}), By.Code.bytes(h0, big, By.Env.with(f, Con{By.Know.loc(big), By.Loads.know(n, big)}), j, False{}), By.Code.bytes(m0, big, By.Env.with(e, [By.Know.loc(big)]), k, False{}), By.Code.bytes(m0, big, By.Env.with(f, [By.Know.loc(big)]), j, False{}), By.Two(big, 140n, 190n), w], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.v{7n}}], Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{9n}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{6n}}}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{9n}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{7n}}}}, {==}, (fill.le(l, m, big, hl), (mul.le(3n, By.Atom.bytes(a, e, big), By.Atom.bytes(a, f, big), atom.le(a, e, f, big, h)), (mono(h0, big, By.Env.with(e, Con{By.Know.loc(big), By.Loads.know(n, big)}), By.Env.with(f, Con{By.Know.loc(big), By.Loads.know(n, big)}), k, j, False{}, False{}, with.le(e, f, Con{By.Know.loc(big), By.Loads.know(n, big)}, Con{By.Know.loc(big), By.Loads.know(n, big)}, big, h, all.refl(Con{By.Know.loc(big), By.Loads.know(n, big)}, big)), hk, {==}, {==}, i1), (mono(m0, big, By.Env.with(e, [By.Know.loc(big)]), By.Env.with(f, [By.Know.loc(big)]), k, j, False{}, False{}, with.le(e, f, [By.Know.loc(big)], [By.Know.loc(big)], big, h, (refl(By.Know.loc(big), big), {==})), hk, {==}, {==}, i2), {==})))))
    case Cd.Code.cut{+as, +c}:
      mono(c, big, By.Atoms.know(as, e), By.Atoms.know(as, f), k, j, l, m, atoms.le(as, e, f, big, h), hk, hl, hs, slim)
